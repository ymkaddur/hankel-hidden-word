import Std

namespace TemporalContracts

abbrev Fault := Nat × Nat

def LeFault (a b : Fault) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2
def plus (a b : Fault) : Fault := (a.1+b.1, a.2+b.2)

theorem fault_add_monotone (a b c d : Fault)
    (h : LeFault a b) (k : LeFault c d) :
    LeFault (plus a c) (plus b d) := by
  exact ⟨Nat.add_le_add h.1 k.1, Nat.add_le_add h.2 k.2⟩

def Frontier {X : Type} (full thin : X → Fault → Prop) : Prop :=
  (∀ x r, thin x r → full x r) ∧
  (∀ x r, full x r → ∃ q, thin x q ∧ LeFault q r)

theorem viable_iff {X : Type} (P Q : X → Fault → Prop)
    (h : Frontier P Q) (x : X) (cap : Fault) :
    (∃ r, P x r ∧ LeFault r cap) ↔
      ∃ r, Q x r ∧ LeFault r cap := by
  constructor
  · intro h0
    obtain ⟨r,hr,hc⟩ := h0
    obtain ⟨q,hq,hl⟩ := h.2 x r hr
    exact ⟨q,hq,⟨Nat.le_trans hl.1 hc.1,Nat.le_trans hl.2 hc.2⟩⟩
  · intro h0
    obtain ⟨r,hr,hc⟩ := h0
    exact ⟨r,h.1 x r hr,hc⟩

def advance {X O : Type} (edge : X → O → X → Fault → Prop)
    (cap : Fault) (o : O) (P : X → Fault → Prop) : X → Fault → Prop :=
  fun y r => ∃ x a b, P x a ∧ edge x o y b ∧ r = plus a b ∧ LeFault r cap

theorem advance_frontier {X O : Type} (edge : X → O → X → Fault → Prop)
    (cap : Fault) (o : O) (P Q : X → Fault → Prop) (h : Frontier P Q) :
    Frontier (advance edge cap o P) (advance edge cap o Q) := by
  constructor
  · intro y r hr
    obtain ⟨x,a,b,hq,he,hr,hc⟩ := hr
    exact ⟨x,a,b,h.1 x a hq,he,hr,hc⟩
  · intro y r hr
    obtain ⟨x,a,b,hp,he,hr,hc⟩ := hr
    obtain ⟨q,hq,hqa⟩ := h.2 x a hp
    have hh := fault_add_monotone q a b b hqa ⟨Nat.le_refl _,Nat.le_refl _⟩
    rw [← hr] at hh
    exact ⟨plus q b,⟨x,q,b,hq,he,rfl,
      ⟨Nat.le_trans hh.1 hc.1,Nat.le_trans hh.2 hc.2⟩⟩,hh⟩

def along {X O : Type} (edge : X → O → X → Fault → Prop)
    (cap : Fault) (P : X → Fault → Prop) : List O → X → Fault → Prop
  | [] => P
  | o :: os => along edge cap (advance edge cap o P) os

theorem history_frontier {X O : Type} (edge : X → O → X → Fault → Prop)
    (cap : Fault) (P Q : X → Fault → Prop) (h : Frontier P Q) (os : List O) :
    Frontier (along edge cap P os) (along edge cap Q os) := by
  induction os generalizing P Q with
  | nil => exact h
  | cons o rest ih =>
    exact ih _ _ (advance_frontier edge cap o P Q h)

def Join {X Y Z : Type} (P : X → Y → Fault → Prop)
    (Q : Y → Z → Fault → Prop) : X → Z → Fault → Prop :=
  fun x z r => ∃ y a b, P x y a ∧ Q y z b ∧ r = plus a b

theorem join_frontier {X Y Z : Type}
    (P P' : X → Y → Fault → Prop) (Q Q' : Y → Z → Fault → Prop)
    (hp : ∀ x, Frontier (P x) (P' x))
    (hq : ∀ y, Frontier (Q y) (Q' y)) (x : X) :
    Frontier (Join P Q x) (Join P' Q' x) := by
  constructor
  · intro z r hr
    obtain ⟨y,a,b,ha,hb,he⟩ := hr
    exact ⟨y,a,b,(hp x).1 y a ha,(hq y).1 z b hb,he⟩
  · intro z r hr
    obtain ⟨y,a,b,ha,hb,he⟩ := hr
    obtain ⟨a',ha',h1⟩ := (hp x).2 y a ha
    obtain ⟨b',hb',h2⟩ := (hq y).2 z b hb
    refine ⟨plus a' b',⟨y,a',b',ha',hb',rfl⟩,?_⟩
    rw [he]
    exact fault_add_monotone a' a b' b h1 h2

def Accepts {E : Type} (P : (E → Int) → Prop)
    (v : E → Int) (budget : Int) : Prop :=
  ∃ u, P u ∧ ∀ e, u e + v e ≤ budget

theorem contextual_threshold_iff {E : Type} (P : (E → Int) → Prop)
    (z : E → Int) (budget : Int) :
    Accepts P (fun e => budget-z e) budget ↔
      ∃ u, P u ∧ ∀ e, u e ≤ z e := by
  constructor
  · intro h
    obtain ⟨u,hu,hc⟩ := h
    refine ⟨u,hu,?_⟩
    intro e
    have hh : u e + (budget-z e) ≤ budget := hc e
    omega
  · intro h
    obtain ⟨u,hu,hc⟩ := h
    refine ⟨u,hu,?_⟩
    intro e
    change u e + (budget-z e) ≤ budget
    have hh := hc e
    omega

theorem contextual_equivalence_iff {E : Type} (P Q : (E → Int) → Prop) :
    (∀ (v : E → Int) (b : Int), Accepts P v b ↔ Accepts Q v b) ↔
    (∀ z : E → Int, (∃ u, P u ∧ ∀ e, u e ≤ z e) ↔
      ∃ u, Q u ∧ ∀ e, u e ≤ z e) := by
  constructor
  · intro h z
    exact (contextual_threshold_iff P z 0).symm.trans
      ((h (fun e => 0-z e) 0).trans (contextual_threshold_iff Q z 0))
  · intro h v b
    have hh := h (fun e => b-v e)
    constructor
    · intro ha
      obtain ⟨u,hu,hc⟩ := ha
      have hh0 : ∃ w, P w ∧ ∀ e, w e ≤ b-v e := ⟨u,hu,fun e => by
        have h0 := hc e
        omega⟩
      obtain ⟨w,hw,hl⟩ := hh.mp hh0
      exact ⟨w,hw,fun e => by have h0 := hl e; omega⟩
    · intro ha
      obtain ⟨u,hu,hc⟩ := ha
      have hh0 : ∃ w, Q w ∧ ∀ e, w e ≤ b-v e := ⟨u,hu,fun e => by
        have h0 := hc e
        omega⟩
      obtain ⟨w,hw,hl⟩ := hh.mpr hh0
      exact ⟨w,hw,fun e => by have h0 := hl e; omega⟩

def clip (cap x : Nat) : Nat := min (cap+1) x

theorem clip_add (cap a b : Nat) :
    clip cap (clip cap a + b) = clip cap (a+b) := by
  unfold clip
  omega

theorem clip_both_add (cap a b : Nat) :
    clip cap (clip cap a + clip cap b) = clip cap (a+b) := by
  unfold clip
  omega

theorem clipped_associativity (cap a b c : Nat) :
    clip cap (clip cap (a+b)+c) = clip cap (a+clip cap (b+c)) := by
  unfold clip
  omega

theorem clip_threshold (cap x b : Nat) (h : b ≤ cap) :
    clip cap x ≤ b ↔ x ≤ b := by
  unfold clip
  omega

def recoverChoice (applied retry : Bool) : Prop := retry = !applied

theorem recovery_injective {X M I : Type} (status : X → I → Bool)
    (enc : X → M) (dec : M → I → Bool)
    (correct : ∀ x i, recoverChoice (status x i) (dec (enc x) i))
    (distinguish : ∀ x y, (∀ i, status x i = status y i) → x = y) :
    Function.Injective enc := by
  intro x y he
  apply distinguish x y
  intro i
  have hx := correct x i
  have hy := correct y i
  unfold recoverChoice at hx hy
  rw [he] at hx
  have h : Bool.not (status x i) = Bool.not (status y i) := hx.symm.trans hy
  cases h1 : status x i <;> cases h2 : status y i <;> simp_all

theorem blind_recovery_impossible {M : Type} (m : M) (dec : M → Bool) :
    ¬ (recoverChoice false (dec m) ∧ recoverChoice true (dec m)) := by
  intro h
  unfold recoverChoice at h
  cases he : dec m <;> simp_all

end TemporalContracts

#print axioms TemporalContracts.fault_add_monotone
#print axioms TemporalContracts.viable_iff
#print axioms TemporalContracts.advance_frontier
#print axioms TemporalContracts.history_frontier
#print axioms TemporalContracts.join_frontier
#print axioms TemporalContracts.contextual_threshold_iff
#print axioms TemporalContracts.contextual_equivalence_iff
#print axioms TemporalContracts.clip_add
#print axioms TemporalContracts.clip_both_add
#print axioms TemporalContracts.clipped_associativity
#print axioms TemporalContracts.clip_threshold
#print axioms TemporalContracts.recovery_injective
#print axioms TemporalContracts.blind_recovery_impossible
