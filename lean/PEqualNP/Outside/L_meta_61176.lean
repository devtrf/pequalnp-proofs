import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61176_aux

namespace HeightExtension

def bitInt (b : Bool) : ℤ := if b then 1 else 0

theorem bit_step {a b : Bool} (e : a ≠ b) :
    bitInt b - bitInt a = 1 ∨ bitInt b - bitInt a = -1 := by
  cases a <;> cases b <;> norm_num [bitInt] at *

variable {V : Type*} {G : SimpleGraph V}

theorem walk_parity (side : V → Bool) (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    {a b : V} (p : G.Walk a b) :
    ((p.length : ℤ) - (bitInt (side b) - bitInt (side a))) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u v w near p ih =>
    have e := bit_step (bip u v near)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem dist_parity (connected : G.Connected) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b) (a b : V) :
    ((G.dist a b : ℤ) - (bitInt (side b) - bitInt (side a))) % 2 = 0 := by
  obtain ⟨p,e⟩ := connected.exists_walk_length_eq_dist a b
  rw [← e]
  exact walk_parity side bip p

theorem walk_limit (H : V → ℤ) (slope : ∀ a b, G.Adj a b → |H a-H b|=1)
    {a b : V} (p : G.Walk a b) : H b-H a ≤ (p.length:ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have upper := neg_le_abs (H u-H v)
    rw [slope u v e] at upper
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem dist_limit (connected : G.Connected) (H : V → ℤ)
    (slope : ∀ a b, G.Adj a b → |H a-H b|=1) (a b : V) :
    H b-H a ≤ (G.dist a b:ℤ) := by
  obtain ⟨p,e⟩ := connected.exists_walk_length_eq_dist a b
  rw [← e]
  exact walk_limit H slope p

theorem extend [Fintype V] (connected : G.Connected) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    (pin : V → Prop) (value : V → ℤ)
    (parity : ∀ a, pin a → (value a-bitInt (side a)) % 2=0)
    (bounded : ∀ a b, pin a → pin b → value b-value a ≤ (G.dist a b:ℤ)) :
    ∃ H : V → ℤ, (∀ a, pin a → H a = value a) ∧
      ∀ a b, G.Adj a b → |H a-H b|=1 := by
  classical
  by_cases occupied : ∃ a, pin a
  · let pins := (Finset.univ : Finset V).filter pin
    let score (a b : V) : ℤ := value a+(G.dist a b:ℤ)
    let values (b : V) := pins.image (fun a => score a b)
    have nonempty (b : V) : (values b).Nonempty := by
      obtain ⟨a,h⟩ := occupied
      exact ⟨score a b,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩⟩
    let H (b : V) := (values b).min' (nonempty b)
    have minimize (a b : V) (ha : pin a) : H b ≤ score a b :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)
    have attainable (b : V) : ∃ a, pin a ∧ H b = score a b := by
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp (Finset.min'_mem (values b) (nonempty b))
      exact ⟨a,(Finset.mem_filter.mp ha).2,e.symm⟩
    have exactPins (b : V) (hb : pin b) : H b = value b := by
      have top := minimize b b hb
      have low : value b ≤ H b := by
        obtain ⟨a,ha,e⟩ := attainable b
        rw [e]
        have u := bounded a b ha hb
        dsimp [score]
        omega
      simp [score] at top
      exact le_antisymm top low
    have edgeUpper (a b : V) (e : G.Adj a b) : H b ≤ H a+1 := by
      obtain ⟨s,hs,eq⟩ := attainable a
      have upper := minimize s b hs
      have tri := connected.dist_triangle (u:=s) (v:=a) (w:=b)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at tri
      dsimp [score] at upper eq
      omega
    have heightPar (a : V) : (H a-bitInt (side a)) % 2=0 := by
      obtain ⟨s,hs,e⟩ := attainable a
      have p := parity s hs
      have pd := dist_parity connected side bip s a
      dsimp [score] at e
      omega
    refine ⟨H,exactPins,fun a b e => ?_⟩
    have u := edgeUpper a b e
    have v := edgeUpper b a e.symm
    have pa := heightPar a
    have pb := heightPar b
    rcases bit_step (bip a b e) with w | w
    · have k : H a-H b=1 ∨ H a-H b= -1 := by omega
      rcases k with x | x <;> norm_num [x]
    · have k : H a-H b=1 ∨ H a-H b= -1 := by omega
      rcases k with x | x <;> norm_num [x]
  · refine ⟨fun a => bitInt (side a),fun a ha => (occupied ⟨a,ha⟩).elim,?_⟩
    intro a b e
    rcases bit_step (bip b a e.symm) with h | h <;> norm_num [h]

end HeightExtension

end PEqualNP.Outside.L_meta_61176_aux

namespace PEqualNP.Outside.L_meta_61176_aux.Majority

variable {I D : Type*}

abbrev Rel (I D : Type*) := I → D → I → D → Prop
abbrev Op (I D : Type*) := I → D → D → D → D

def IsMajority (m : Op I D) : Prop :=
  ∀ i a b, m i a a b = a ∧ m i a b a = a ∧ m i b a a = a

def Preserves (m : Op I D) (r : Rel I D) : Prop :=
  ∀ i j a b c x y z, r i a j x → r i b j y → r i c j z → r i (m i a b c) j (m j x y z)

def Symmetric (r : Rel I D) : Prop := ∀ i a j b, r i a j b ↔ r j b i a

def Matches (S : Finset I) (a h : I → D) : Prop := ∀ i ∈ S, h i = a i

def Satisfies (r : Rel I D) (S : Finset I) (h : I → D) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, r i (h i) j (h j)

theorem assemble [DecidableEq I] {m : Op I D} (hm : IsMajority m)
    {F : (I → D) → Prop}
    (closed : ∀ f g h, F f → F g → F h → F (fun i => m i (f i) (g i) (h i)))
    (inhabited : ∃ h, F h) (a : I → D) (S : Finset I)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, ∃ h, F h ∧ h i = a i ∧ h j = a j) :
    ∃ h, F h ∧ Matches S a h := by
  classical
  have solve : ∀ k : Nat, ∀ T : Finset I, T.card = k → T ⊆ S →
      ∃ h, F h ∧ Matches T a h := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T hk sub
      by_cases empty : T = ∅
      · obtain ⟨h, hh⟩ := inhabited
        exact ⟨h, hh, by simp [Matches, empty]⟩
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      by_cases one : T.erase x = ∅
      · obtain ⟨h, hh, h₁, _⟩ := pairs x (sub hx) x (sub hx)
        refine ⟨h, hh, fun i hi => ?_⟩
        by_cases eq : i = x
        · simpa [eq] using h₁
        · have : i ∈ T.erase x := Finset.mem_erase.mpr ⟨eq, hi⟩
          simp [one] at this
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr one
      obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
      by_cases two : (T.erase x).erase y = ∅
      · obtain ⟨h, hh, h₁, h₂⟩ := pairs x (sub hx) y (sub hyT)
        refine ⟨h, hh, fun i hi => ?_⟩
        by_cases eqx : i = x
        · simpa [eqx] using h₁
        by_cases eqy : i = y
        · simpa [eqy] using h₂
        have : i ∈ (T.erase x).erase y := Finset.mem_erase.mpr
          ⟨eqy, Finset.mem_erase.mpr ⟨eqx, hi⟩⟩
        simp [two] at this
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr two
      obtain ⟨hzy, hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hz
      have without (i : I) (hi : i ∈ T) : ∃ h, F h ∧ Matches (T.erase i) a h :=
        ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem hi) _ rfl
          (fun _ ht => sub (Finset.mem_of_mem_erase ht))
      obtain ⟨f, hf, fx⟩ := without x hx
      obtain ⟨g, hg, gy⟩ := without y hyT
      obtain ⟨h, hh, hz⟩ := without z hzT
      refine ⟨_, closed f g h hf hg hh, fun i hi => ?_⟩
      by_cases hix : i = x
      · subst i
        rw [gy x (Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩), hz x (Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩)]
        exact (hm x _ _).2.2
      by_cases hiy : i = y
      · subst i
        rw [fx y (Finset.mem_erase.mpr ⟨hyx, hyT⟩), hz y (Finset.mem_erase.mpr ⟨Ne.symm hzy, hyT⟩)]
        exact (hm y _ _).2.1
      rw [fx i (Finset.mem_erase.mpr ⟨hix, hi⟩), gy i (Finset.mem_erase.mpr ⟨hiy, hi⟩)]
      exact (hm i _ _).1
  exact solve S.card S rfl (fun _ h => h)

theorem satisfies_closed {m : Op I D} {r : Rel I D} (pres : Preserves m r)
    {S : Finset I} {f g h : I → D} (hf : Satisfies r S f)
    (hg : Satisfies r S g) (hh : Satisfies r S h) :
    Satisfies r S (fun i => m i (f i) (g i) (h i)) := by
  intro i hi j hj
  exact pres i j _ _ _ _ _ _ (hf i hi j hj) (hg i hi j hj) (hh i hi j hj)

def Active (r : Rel I D) (S : Finset I) (k : I) (c : D) : Prop :=
  r k c k c ∧ ∀ i ∈ S, ∃ a, r k c i a

def Drop (r : Rel I D) (S : Finset I) (k : I) : Rel I D :=
  fun i a j b => r i a j b ∧ ∃ c, Active r S k c ∧ r k c i a ∧ r k c j b

theorem drop_symmetric {r : Rel I D} (sym : Symmetric r) {S : Finset I} {k : I} :
    Symmetric (Drop r S k) := by
  intro i a j b
  constructor
  · rintro ⟨h, c, hc, hi, hj⟩
    exact ⟨(sym i a j b).mp h, c, hc, hj, hi⟩
  · rintro ⟨h, c, hc, hj, hi⟩
    exact ⟨(sym i a j b).mpr h, c, hc, hi, hj⟩

theorem active_preserved {r : Rel I D} {m : Op I D} (pres : Preserves m r)
    {S : Finset I} {k : I} {a b c : D} (ha : Active r S k a)
    (hb : Active r S k b) (hc : Active r S k c) : Active r S k (m k a b c) := by
  refine ⟨pres _ _ _ _ _ _ _ _ ha.1 hb.1 hc.1, fun i hi => ?_⟩
  obtain ⟨x, hx⟩ := ha.2 i hi
  obtain ⟨y, hy⟩ := hb.2 i hi
  obtain ⟨z, hz⟩ := hc.2 i hi
  exact ⟨m i x y z, pres _ _ _ _ _ _ _ _ hx hy hz⟩

theorem drop_preserved {r : Rel I D} {m : Op I D} (pres : Preserves m r)
    {S : Finset I} {k : I} : Preserves m (Drop r S k) := by
  intro i j a b c x y z ha hb hc
  obtain ⟨ha, ua, hUa, ei₁, ej₁⟩ := ha
  obtain ⟨hb, ub, hUb, ei₂, ej₂⟩ := hb
  obtain ⟨hc, uc, hUc, ei₃, ej₃⟩ := hc
  exact ⟨pres _ _ _ _ _ _ _ _ ha hb hc, m k ua ub uc,
    active_preserved pres hUa hUb hUc,
    pres _ _ _ _ _ _ _ _ ei₁ ei₂ ei₃, pres _ _ _ _ _ _ _ _ ej₁ ej₂ ej₃⟩

theorem drop_iff [DecidableEq I] {m : Op I D} (hm : IsMajority m) {r : Rel I D}
    (pres : Preserves m r) (sym : Symmetric r) (S : Finset I) (k : I) (hk : k ∉ S) :
    (∃ h, Satisfies r (insert k S) h) ↔
      (∃ c, Active r S k c) ∧ (∃ h, Satisfies (Drop r S k) S h) := by
  classical
  constructor
  · rintro ⟨h, hh⟩
    have root : k ∈ insert k S := Finset.mem_insert_self _ _
    have act : Active r S k (h k) :=
      ⟨hh _ root _ root, fun i hi => ⟨h i, hh _ root _ (Finset.mem_insert_of_mem hi)⟩⟩
    exact ⟨⟨h k, act⟩, h, fun i hi j hj =>
      ⟨hh i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj), h k,
        act, hh _ root _ (Finset.mem_insert_of_mem hi),
        hh _ root _ (Finset.mem_insert_of_mem hj)⟩⟩
  · rintro ⟨⟨v, hv⟩, ⟨a, ha⟩⟩
    let Star := fun h : I → D => ∃ c, r k c k c ∧ ∀ i ∈ S, r k c i (h i)
    have starOf {c : D} (hc : Active r S k c) (i j : I) (x y : D)
        (hi : i ∈ S → r k c i x) (hj : j ∈ S → r k c j y)
        (same : i = j → x = y) : ∃ h, Star h ∧ h i = x ∧ h j = y := by
      let h : I → D := fun t => if t = i then x else if t = j then y else
        if ht : t ∈ S then Classical.choose (hc.2 t ht) else c
      refine ⟨h, ⟨c, hc.1, fun t ht => ?_⟩, by simp [h], ?_⟩
      · by_cases ti : t = i
        · simpa [h, ti] using hi (ti ▸ ht)
        by_cases tj : t = j
        · have hji : j ≠ i := fun he => ti (tj.trans he)
          simpa [h, tj, hji] using hj (tj ▸ ht)
        simpa [h, ti, tj, ht] using Classical.choose_spec (hc.2 t ht)
      · by_cases eq : i = j
        · simp [h, eq, same eq]
        · simp [h, Ne.symm eq]
    have inhabited : ∃ h, Star h := by
      let h : I → D := fun t => if ht : t ∈ S then Classical.choose (hv.2 t ht) else v
      exact ⟨h, v, hv.1, fun t ht => by
        simpa [h, ht] using Classical.choose_spec (hv.2 t ht)⟩
    have close : ∀ f g h, Star f → Star g → Star h → Star (fun i => m i (f i) (g i) (h i)) := by
      rintro f g h ⟨x, hx₀, hx⟩ ⟨y, hy₀, hy⟩ ⟨z, hz₀, hz⟩
      exact ⟨m k x y z, pres _ _ _ _ _ _ _ _ hx₀ hy₀ hz₀,
        fun i hi => pres _ _ _ _ _ _ _ _ (hx i hi) (hy i hi) (hz i hi)⟩
    have pairs : ∀ i ∈ S, ∀ j ∈ S, ∃ h, Star h ∧ h i = a i ∧ h j = a j := by
      intro i hi j hj
      obtain ⟨_, c, hc, xi, xj⟩ := ha i hi j hj
      exact starOf hc i j _ _ (fun _ => xi) (fun _ => xj) (by rintro rfl; rfl)
    obtain ⟨h, ⟨c, hc₀, hc⟩, agrees⟩ := assemble hm close inhabited a S pairs
    refine ⟨fun i => if i = k then c else a i, fun i hi j hj => ?_⟩
    by_cases ei : i = k
    · subst i
      by_cases ej : j = k
      · subst j
        simpa using hc₀
      · have jS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left ej
        simpa [ej, agrees j jS] using hc j jS
    · have iS : i ∈ S := (Finset.mem_insert.mp hi).resolve_left ei
      by_cases ej : j = k
      · subst j
        simpa [ei, agrees i iS] using (sym k c i (h i)).mp (hc i iS)
      · have jS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left ej
        simpa [ei, ej] using (ha i iS j jS).1

def Pin (r : Rel I D) (allowed : I → D → Prop) : Rel I D :=
  fun i a j b => r i a j b ∧ allowed i a ∧ allowed j b

theorem pin_symm {r : Rel I D} (sym : Symmetric r) (allowed : I → D → Prop) :
    Symmetric (Pin r allowed) := by
  intro i a j b
  exact ⟨fun h => ⟨(sym i a j b).mp h.1, h.2.2, h.2.1⟩,
    fun h => ⟨(sym i a j b).mpr h.1, h.2.2, h.2.1⟩⟩

theorem pin_preserves {m : Op I D} {r : Rel I D} (pres : Preserves m r)
    {allowed : I → D → Prop} (close : ∀ i a b c, allowed i a → allowed i b → allowed i c → allowed i (m i a b c)) :
    Preserves m (Pin r allowed) := by
  intro i j a b c x y z ha hb hc
  exact ⟨pres _ _ _ _ _ _ _ _ ha.1 hb.1 hc.1,
    close _ _ _ _ ha.2.1 hb.2.1 hc.2.1, close _ _ _ _ ha.2.2 hb.2.2 hc.2.2⟩

end PEqualNP.Outside.L_meta_61176_aux.Majority

namespace PEqualNP.Outside.L_meta_61176_aux

open Majority

abbrev Sites (p : Nat) := Fin (p+1)
abbrev Labels (d : Nat) := Fin (d+1)
abbrev MenuIndex (K : Nat) := Fin (2*K+1)

def Menu {q K : Nat} (M : Fin q → MenuIndex K → Bool) (e : Fin q) (z : ℤ) : Prop :=
  ∃ k : MenuIndex K, z = (k.val : ℤ)-K ∧ M e k = true

def Relation {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ)
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) : Majority.Rel (Sites p) (Labels d) :=
  let unary := fun i a => A i a = true ∧ |6*(lev i a)| ≤ (G.dist root (tip i) : ℤ)
  fun i a j b => unary i a ∧ unary j b ∧ (i = j → a = b) ∧
    |6*(lev i a-lev j b)| ≤ (G.dist (tip i) (tip j) : ℤ) ∧
    (∀ e, u e = i → v e = j → Menu M e (lev j b-lev i a)) ∧
    (∀ e, u e = j → v e = i → Menu M e (lev i a-lev j b))

def Good {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ)
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) (a : Sites p → Labels d) : Prop :=
  (∀ i, A i (a i) = true) ∧
  ∃ (H : Fin n → ℤ) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
    H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : ℤ)) ∧
    (∀ x y, G.Adj x y → |H x-H y|=1) ∧ (∀ i, H (tip i)=6*lev i (a i)) ∧
    ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
      Menu M e (lev (v e) (a (v e))-lev (u e) (a (u e)))

theorem relation_symm {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ)
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) :
    Majority.Symmetric (Relation G root tip u v lev A M) := by
  intro i a j b
  have dij : G.dist (tip j) (tip i) = G.dist (tip i) (tip j) := SimpleGraph.dist_comm
  have e : |6*(lev j b - lev i a)| = |6*(lev i a - lev j b)| := by
    rw [show 6*(lev j b-lev i a) = -(6*(lev i a-lev j b)) by ring, abs_neg]
  simp only [Relation, dij, e]
  constructor
  · rintro ⟨ha, hb, s, d, x, y⟩
    exact ⟨hb, ha, fun he => (s he.symm).symm, d, y, x⟩
  · rintro ⟨hb, ha, s, d, y, x⟩
    exact ⟨ha, hb, fun he => (s he.symm).symm, d, x, y⟩

theorem extendIndexed {V S : Type*} [Fintype V] {G : SimpleGraph V}
    (connected : G.Connected) (side : V → Bool) (bip : ∀ x y, G.Adj x y → side x ≠ side y)
    (loc : S → V) (hei : S → ℤ) (locSide : ∀ i, side (loc i) = false)
    (even : ∀ i, hei i % 2 = 0)
    (diff : ∀ i j, |hei i-hei j| ≤ (G.dist (loc i) (loc j) : ℤ)) :
    ∃ H : V → ℤ, (∀ i, H (loc i) = hei i) ∧ ∀ x y, G.Adj x y → |H x-H y|=1 := by
  classical
  let pin : V → Prop := fun x => ∃ i, loc i = x
  let val : V → ℤ := fun x => if hx : pin x then hei (Classical.choose hx) else 0
  have equal (i j : S) (h : loc i = loc j) : hei i = hei j := by
    have d := diff i j
    rw [h, SimpleGraph.dist_self, Nat.cast_zero] at d
    have a := le_abs_self (hei i-hei j)
    have b := neg_le_abs (hei i-hei j)
    omega
  have chosen (i : S) : val (loc i) = hei i := by
    have h : pin (loc i) := ⟨i, rfl⟩
    simp only [val, dite_eq_left h]
    exact equal _ i (Classical.choose_spec h)
  have parity : ∀ x, pin x → (val x - HeightExtension.bitInt (side x)) % 2 = 0 := by
    rintro _ ⟨i,rfl⟩
    simpa [chosen, locSide, HeightExtension.bitInt] using even i
  have bound : ∀ x y, pin x → pin y → val y-val x ≤ (G.dist x y : ℤ) := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [chosen, chosen]
    have d := diff i j
    calc
      hei j-hei i = -(hei i-hei j) := by ring
      _ ≤ _ := (neg_le_abs _).trans d
  obtain ⟨H, hpin, slope⟩ := HeightExtension.extend connected side bip pin val parity bound
  exact ⟨H, fun i => (hpin _ ⟨i,rfl⟩).trans (chosen i), slope⟩

def color (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by
  have lo := Int.emod_nonneg z (by decide : (3:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 3)
  omega⟩

theorem color_val (z : ℤ) : ((color z).val : ℤ) = z % 3 :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))

theorem heightBound {n : Nat} {G : SimpleGraph (Fin n)} (conn : G.Connected)
    (H : Fin n → ℤ) (slope : ∀ x y, G.Adj x y → |H x-H y|=1) (x y : Fin n) :
    |H x-H y| ≤ (G.dist x y : ℤ) := by
  have l := HeightExtension.dist_limit conn H slope x y
  have r := HeightExtension.dist_limit conn H slope y x
  rw [show G.dist y x = G.dist x y from SimpleGraph.dist_comm] at r
  exact abs_le.mpr ⟨by omega, r⟩

theorem good_iff {n p d q K : Nat} {G : SimpleGraph (Fin n)} {side : Fin n → Bool}
    {root : Fin n} {tip : Sites p → Fin n} {u v : Fin q → Sites p} {lev : Sites p → Labels d → ℤ}
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool)
    (conn : G.Connected) (rootSide : side root = false)
    (bip : ∀ x y, G.Adj x y → side x ≠ side y) (tipSide : ∀ i, side (tip i) = false)
    (a : Sites p → Labels d) :
    Good G root tip u v lev A M a ↔ Satisfies (Relation G root tip u v lev A M) Finset.univ a := by
  classical
  constructor
  · rintro ⟨aa, H, f, mid, hr, _, slope, tips, menus⟩
    intro i _ j _
    have unary (t : Sites p) : |6*lev t (a t)| ≤ (G.dist root (tip t) : ℤ) := by
      have h := heightBound conn H slope root (tip t)
      rw [hr, tips, zero_sub, abs_neg] at h
      exact h
    have d := heightBound conn H slope (tip i) (tip j)
    rw [tips, tips, ← mul_sub] at d
    exact ⟨⟨aa i, unary i⟩, ⟨aa j, unary j⟩, by rintro rfl; rfl, d,
      fun e he hf => by simpa [he,hf] using (menus e).2.2,
      fun e he hf => by simpa [he,hf] using (menus e).2.2⟩
  · intro all
    have h (i j : Sites p) := all i (Finset.mem_univ _) j (Finset.mem_univ _)
    let loc : Option (Sites p) → Fin n := fun i => i.elim root tip
    let hei : Option (Sites p) → ℤ := fun i => i.elim 0 (fun j => 6*lev j (a j))
    have sideLoc (i : Option (Sites p)) : side (loc i) = false := by
      cases i with
      | none => exact rootSide
      | some i => exact tipSide i
    have even (i : Option (Sites p)) : hei i % 2 = 0 := by
      cases i with
      | none => rfl
      | some i => change (6*lev i (a i)) % 2 = 0; omega
    have dist (i j : Option (Sites p)) : |hei i-hei j| ≤ (G.dist (loc i) (loc j) : ℤ) := by
      cases i with
      | none =>
        cases j with
        | none => simp [loc, hei]
        | some j => simpa [loc, hei] using (h j j).1.2
      | some i =>
        cases j with
        | none => simpa [loc, hei, SimpleGraph.dist_comm] using (h i i).1.2
        | some j => simpa [loc, hei, mul_sub] using (h i j).2.2.2.1
    obtain ⟨H, exactHeights, slope⟩ := extendIndexed conn side bip loc hei sideLoc even dist
    have ht (i : Sites p) : H (tip i) = 6*lev i (a i) := exactHeights (some i)
    have colors (i : Sites p) : color (H (tip i)) = 0 := by
      apply Fin.ext
      have eq : ((color (H (tip i))).val : ℤ) = (6*lev i (a i)) % 3 :=
        (color_val _).trans (congrArg (fun z : ℤ => z % 3) (ht i))
      change (color (H (tip i))).val = 0
      omega
    refine ⟨fun i => (h i i).1.1, H, (fun x => color (H x)), (fun _ => (1 : Fin 3)),
      exactHeights none, fun x => (color_val (H x)).symm, slope, ht, fun e => ?_⟩
    refine ⟨?_, ?_, (h (u e) (v e)).2.2.2.2.1 e rfl rfl⟩
    · change (1 : Fin 3) ≠ color (H (tip (u e)))
      rw [colors]
      decide
    · change (1 : Fin 3) ≠ color (H (tip (v e)))
      rw [colors]
      decide

end PEqualNP.Outside.L_meta_61176_aux

namespace PEqualNP.Outside.L_meta_61176_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def dep (B : Bank n) (i : Nat) : Nat := (⟨B.gates,i⟩ : Circuit).depth n

def Has (B : Bank n) (d : Nat) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, B.dep i ≤ d ∧ ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {d f}, B.Has d f → D.Has d f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [Monotone2],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has 0 (fun x => x i) := by
  refine ⟨i,i.isLt,?_,?_⟩
  · simp [dep,empty,Circuit.depth,Circuit.depths,List.getD_eq_getElem?_getD,i.isLt]
  · intro x
    simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a≤b) : B.Has b f := by
  obtain ⟨i,h,d,e⟩:=h
  exact ⟨i,h,d.trans le,e⟩

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma depthLen (gs : List Gate) (n : Nat) :
    ((⟨gs,0⟩ : Circuit).depths n).length = n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih =>
    simp [Circuit.depths,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate) (d : Nat)
    (ok : g.op ∈ ({GateOp.and, .or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length)
    (bound : (g.inputs.map B.dep).foldr max 0 ≤ d) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      mono := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.mono g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hd : ((⟨D.gates,0⟩ : Circuit).depths n) =
      ((⟨B.gates,0⟩ : Circuit).depths n) ++ [(g.inputs.map B.dep).foldr max 0+1] := by
    simp [D,Circuit.depths,List.foldl_append]
    rfl
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  have dh := depthLen B.gates n
  have depthAt (C : Bank n) (i : Nat) : C.dep i = ((⟨C.gates,0⟩ : Circuit).depths n).getD i 0 := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_,?_⟩
  · intro dz f hf
    obtain ⟨i,hi,dd,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_,?_⟩
    · rwa [depthAt,hd,List.getD_append _ _ _ _ (by omega)]
    · intro x
      unfold val
      rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
      exact he x
  · rw [depthAt,hd,←dh]
    simpa [List.getD_eq_getElem?_getD] using Nat.succ_le_succ bound
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has 1 (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ 0 (by simp) (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ 0 (by simp) (by simp) (by simp)

lemma meet {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x && g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma join {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x || g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma collectList {α : Type} (B : Bank n) (l : List α) (cost : Nat) (P : α → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

def Wire (B : Bank n) (f : BitFn n) : Prop := ∃ d, B.Has d f

theorem Wire.extend {B D : Bank n} {f : BitFn n} (h : B.Wire f) (ext : B.Ext D) : D.Wire f :=
  ⟨h.choose,ext h.choose_spec⟩

theorem literal {B : Bank n} (ext : (Bank.empty n).Ext B) (i : Fin n) :
    B.Wire (fun x => x i) := ⟨0,ext (Bank.input i)⟩

theorem constant (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Wire (fun _ => b)) :=
  (B.const b).weaken le_rfl (fun _ h => ⟨1,h⟩)

theorem andWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x && g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.meet (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem orWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x || g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.join (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem collect {A : Type} [Fintype A] (B : Bank n) (cost : ℕ) (P : A → Bank n → Prop)
    (keep : ∀ {B D : Bank n}, B.Ext D → ∀ i, P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (Fintype.card A * cost) (fun D => ∀ i, P i D) := by
  classical
  simpa using B.collectList (Finset.univ : Finset A).toList cost P keep (fun D e i _ => emit D e i)

end Bank

end PEqualNP.Outside.L_meta_61176_aux

namespace PEqualNP.Outside.L_meta_61176_aux

namespace Bank

variable {n : ℕ}

private theorem goodAllList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.all fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant true
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      andWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def all {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.all (fun i => f i x)

theorem all_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    all f x = true ↔ ∀ a, f a x = true := by
  classical
  simp [all,List.all_eq_true]

theorem andAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (all f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).all fun g => g x) = all f := by
    funext x
    simp [all,source,List.all_map,Function.comp_def]
  rw [← e]
  simpa [source] using goodAllList B (source.map f) need

end Bank
end PEqualNP.Outside.L_meta_61176_aux

namespace PEqualNP.Outside.L_meta_61176_aux

namespace Bank

variable {n : ℕ}

private theorem anyList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.any fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant false
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      orWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def any {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.any (fun i => f i x)

theorem any_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    any f x = true ↔ ∃ a, f a x = true := by
  classical
  simp [any,List.any_eq_true]

theorem orAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (any f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).any fun g => g x) = any f := by
    funext x
    simp [any,source,List.any_map,Function.comp_def]
  rw [← e]
  simpa [source] using anyList B (source.map f) need

end Bank

end PEqualNP.Outside.L_meta_61176_aux

namespace PEqualNP.Outside.L_meta_61176_aux.WallCircuit

open Majority

variable {N : Nat} {I D : Type} [Fintype I] [Fintype D] [DecidableEq I] [Nonempty D]

abbrev Table (N : Nat) (I D : Type) := I → D → I → D → BitFn N

def Reading (r : Table N I D) (x : Fin N → Bool) : Majority.Rel I D :=
  fun i a j b => r i a j b x = true

noncomputable def neighbor (r : Table N I D) (S : Finset I) (k : I) (c : D) (i : I) : BitFn N :=
  if i ∈ S then Bank.any (fun a : D => r k c i a) else fun _ => true

noncomputable def available (r : Table N I D) (S : Finset I) (k : I) (c : D) : BitFn N :=
  fun x => r k c k c x && Bank.all (neighbor r S k c) x

noncomputable def term (r : Table N I D) (S : Finset I) (k : I) (i : I) (a : D) (j : I) (b c : D) : BitFn N :=
  fun x => (available r S k c x && r k c i a x) && r k c j b x

noncomputable def changeTable (r : Table N I D) (S : Finset I) (k : I) : Table N I D :=
  fun i a j b x => r i a j b x && Bank.any (term r S k i a j b) x

noncomputable def isActive (r : Table N I D) (S : Finset I) (k : I) : BitFn N :=
  Bank.any (available r S k)

noncomputable def solve (r : Table N I D) : List I → BitFn N
  | [] => fun _ => true
  | k :: rest => fun x => isActive r rest.toFinset k x && solve (changeTable r rest.toFinset k) rest x

theorem available_spec (r : Table N I D) (S : Finset I) (k : I) (c : D) (x : Fin N → Bool) :
    available r S k c x = true ↔ Active (Reading r x) S k c := by
  simp only [available, Bool.and_eq_true, Bank.all_true, Active, Reading]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    simpa [neighbor, hi, Bank.any_true] using h i
  · intro h i
    by_cases hi : i ∈ S
    · simpa [neighbor, hi, Bank.any_true] using h i hi
    · simp [neighbor, hi]

theorem change_spec (r : Table N I D) (S : Finset I) (k : I) (x : Fin N → Bool) :
    Reading (changeTable r S k) x = Drop (Reading r x) S k := by
  funext i a j b
  apply propext
  simp only [Reading, changeTable, Bool.and_eq_true, Bank.any_true, term, Drop, ← available_spec]
  constructor
  · rintro ⟨h, c, ⟨ha, hi⟩, hj⟩
    exact ⟨h, c, ha, hi, hj⟩
  · rintro ⟨h, c, ha, hi, hj⟩
    exact ⟨h, c, ⟨ha, hi⟩, hj⟩

theorem solve_spec (r : Table N I D) (l : List I) (nl : l.Nodup) {m : Op I D}
    (hm : IsMajority m) (x : Fin N → Bool) (sym : Majority.Symmetric (Reading r x))
    (closed : Preserves m (Reading r x)) :
    solve r l x = true ↔ ∃ h, Satisfies (Reading r x) l.toFinset h := by
  classical
  induction l generalizing r with
  | nil =>
    constructor
    · intro _
      let f : I → D := fun _ => Classical.choice (inferInstance : Nonempty D)
      exact ⟨f, by simp [Satisfies]⟩
    · intro _
      rfl
  | cons k rest ih =>
    have nk : k ∉ rest.toFinset := by simpa using (List.nodup_cons.mp nl).1
    simp only [solve, Bool.and_eq_true, isActive, Bank.any_true, available_spec,
      List.toFinset_cons]
    rw [ih _ (List.nodup_cons.mp nl).2 (by rw [change_spec]; exact drop_symmetric sym)
      (by rw [change_spec]; exact drop_preserved closed), change_spec]
    exact (drop_iff hm closed sym rest.toFinset k nk).symm

def capacity (a b : Nat) : Nat :=
  b * (a * (b+1) + (a+1) + 1) + (a*b)*(a*b)*(b*2+(b+1)+1) + (b+1)

theorem compileAvailable (B : Bank N) (r : Table N I D) (S : Finset I) (k : I) (c : D)
    (old : ∀ i a j b, B.Wire (r i a j b)) :
    B.Grow (Fintype.card I * (Fintype.card D+1) + (Fintype.card I+1) + 1)
      (fun E => E.Wire (available r S k c)) := by
  classical
  have d := B.collect (A:=I) (Fintype.card D+1) (fun i E => E.Wire (neighbor r S k c i))
    (fun e _ h => h.extend e) (by
      intro E e i
      by_cases h : i ∈ S
      · simpa [neighbor,h] using E.orAll (fun a : D => r k c i a)
          (fun a => (old k c i a).extend e)
      · simpa [neighbor,h] using (E.constant true).weaken
          (show 1 ≤ Fintype.card D+1 by omega) (fun _ x => x))
  obtain ⟨E, e, sz, w⟩ := d
  obtain ⟨F, e₂, sz₂, w₂⟩ := E.andAll (neighbor r S k c) w
  obtain ⟨H, e₃, sz₃, w₃⟩ := Bank.andWire ((old k c k c).extend e |>.extend e₂) w₂
  exact ⟨H, fun h => e₃ (e₂ (e h)), by omega, w₃⟩

theorem compileTerm (B : Bank N) {r : Table N I D} {S : Finset I} {k i j : I} {a b c : D}
    (old : ∀ i a j b, B.Wire (r i a j b)) (ready : B.Wire (available r S k c)) :
    B.Grow 2 (fun E => E.Wire (term r S k i a j b c)) := by
  exact (Bank.andWire ready (old k c i a)).bind (fun _ e w =>
    Bank.andWire w ((old k c j b).extend e))

theorem compileChange (B : Bank N) (r : Table N I D) (S : Finset I) (k i j : I) (a b : D)
    (old : ∀ i a j b, B.Wire (r i a j b)) (ready : ∀ c, B.Wire (available r S k c)) :
    B.Grow (Fintype.card D*2+(Fintype.card D+1)+1)
      (fun E => E.Wire (changeTable r S k i a j b)) := by
  classical
  have bank := B.collect (A:=D) 2 (fun c E => E.Wire (term r S k i a j b c))
    (fun e _ h => h.extend e) (fun E e c =>
      compileTerm E (r:=r) (S:=S) (i:=i) (j:=j) (a:=a) (b:=b) (fun i a j b => (old i a j b).extend e) ((ready c).extend e))
  obtain ⟨E, e, sz, w⟩ := bank
  obtain ⟨F, e₂, sz₂, w₂⟩ := E.orAll (term r S k i a j b) w
  obtain ⟨H, e₃, sz₃, w₃⟩ := Bank.andWire ((old i a j b).extend e |>.extend e₂) w₂
  exact ⟨H, fun h => e₃ (e₂ (e h)), by omega, w₃⟩

theorem compileStep (B : Bank N) (r : Table N I D) (S : Finset I) (k : I)
    (old : ∀ i a j b, B.Wire (r i a j b)) :
    B.Grow (capacity (Fintype.card I) (Fintype.card D))
      (fun E => E.Wire (isActive r S k) ∧ ∀ i a j b, E.Wire (changeTable r S k i a j b)) := by
  classical
  have bank := B.collect (A:=D) (Fintype.card I * (Fintype.card D+1) + (Fintype.card I+1) + 1)
    (fun c E => E.Wire (available r S k c)) (fun e _ w => w.extend e)
    (fun E e c => compileAvailable E r S k c (fun i a j b => (old i a j b).extend e))

  obtain ⟨E, ext, bound, ready⟩ := bank
  have table := E.collect (Fintype.card D*2+(Fintype.card D+1)+1)
    (fun z : (I × D) × (I × D) => fun W => W.Wire (changeTable r S k z.1.1 z.1.2 z.2.1 z.2.2))
    (fun step _ w => w.extend step) (fun W e z =>
      compileChange W r S k z.1.1 z.2.1 z.1.2 z.2.2
        (fun i a j b => (old i a j b).extend ext |>.extend e) (fun c => (ready c).extend e))
  obtain ⟨W, ext₂, bound₂, pair⟩ := table
  obtain ⟨F, ext₃, bound₃, act⟩ := W.orAll (available r S k) (fun c => (ready c).extend ext₂)
  refine ⟨F, fun h => ext₃ (ext₂ (ext h)), ?_, act, fun i a j b => (pair ((i,a),(j,b))).extend ext₃⟩
  simp only [capacity, Fintype.card_prod] at bound₂ ⊢
  omega

theorem compileSolve (B : Bank N) (r : Table N I D) (l : List I)
    (old : ∀ i a j b, B.Wire (r i a j b)) :
    B.Grow (l.length*(capacity (Fintype.card I) (Fintype.card D)+1) + 1)
      (fun E => E.Wire (solve r l)) := by
  classical
  induction l generalizing B r with
  | nil => simpa [solve] using B.constant true
  | cons k tail ih =>
    have first := compileStep B r tail.toFinset k old
    have all := first.bind (fun W ext h =>
      (ih W _ h.2).bind (fun _ ext₂ answer => Bank.andWire (h.1.extend ext₂) answer))
    apply all.weaken _ (fun _ h => h)
    simp only [List.length_cons, Nat.succ_mul]
    omega

end PEqualNP.Outside.L_meta_61176_aux.WallCircuit

namespace PEqualNP.Outside.L_meta_61176_aux

open WallCircuit

abbrev ACount (p d : Nat) := (p+1)*(d+1)
abbrev MCount (q K : Nat) := q*(2*K+1)
abbrev InputCount (p d q K : Nat) := ACount p d + MCount q K + 2

def siteAddr {p d q K : Nat} (i : Sites p) (a : Labels d) : Fin (InputCount p d q K) :=
  Fin.castAdd 2 (Fin.castAdd (MCount q K) (finProdFinEquiv (i,a)))

def menuAddr {p d q K : Nat} (e : Fin q) (k : MenuIndex K) : Fin (InputCount p d q K) :=
  Fin.castAdd 2 (Fin.natAdd (ACount p d) (finProdFinEquiv (e,k)))

def flat {r s : Nat} (f : Fin r → Fin s → Bool) : Fin (r*s) → Bool :=
  fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem flat_list {r s : Nat} (f : Fin r → Fin s → Bool) :
    List.ofFn (flat f) = (List.ofFn (fun i => List.ofFn (f i))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  have addr : flat f (finProdFinEquiv (i,j))=f i j := by simp [flat]
  convert addr using 2
  apply Fin.ext
  simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]

def pack {p d q K : Nat} (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) :
    Fin (InputCount p d q K) → Bool :=
  Fin.append (Fin.append (flat A) (flat M)) (![false,true] : Fin 2 → Bool)

theorem pack_site {p d q K : Nat} (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool)
    (i : Sites p) (a : Labels d) : pack A M (siteAddr (q:=q) (K:=K) i a) = A i a := by
  simp [pack, siteAddr, flat]

theorem pack_menu {p d q K : Nat} (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool)
    (e : Fin q) (k : MenuIndex K) : pack A M (menuAddr (p:=p) (d:=d) e k) = M e k := by
  simp [pack, menuAddr, flat]

theorem pack_list {p d q K : Nat} (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) :
    List.ofFn (pack A M) = (List.ofFn (fun i => List.ofFn (A i))).flatten ++
      (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true] := by
  have c : List.ofFn (![false,true] : Fin 2 → Bool) = [false,true] := by decide
  simp only [pack, List.ofFn_fin_append, flat_list, c, List.append_assoc]

def StaticOK {n p d : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (lev : Sites p → Labels d → ℤ)
    (i : Sites p) (a : Labels d) (j : Sites p) (b : Labels d) : Prop :=
  |6*lev i a| ≤ (G.dist root (tip i) : ℤ) ∧ |6*lev j b| ≤ (G.dist root (tip j) : ℤ) ∧
    (i = j → a = b) ∧ |6*(lev i a-lev j b)| ≤ (G.dist (tip i) (tip j) : ℤ)

noncomputable def menuPiece {p d q K : Nat} (e : Fin q) (z : ℤ) (k : MenuIndex K) :
    BitFn (InputCount p d q K) :=
  if z = (k.val : ℤ)-K then fun x => x (menuAddr e k) else fun _ => false

noncomputable def wallCheck {p d q K : Nat} (u v : Fin q → Sites p)
    (i j : Sites p) (z : ℤ) (t : Fin q × Bool) : BitFn (InputCount p d q K) :=
  if t.2 then
    if u t.1 = j ∧ v t.1 = i then Bank.any (menuPiece t.1 (-z)) else fun _ => true
  else
    if u t.1 = i ∧ v t.1 = j then Bank.any (menuPiece t.1 z) else fun _ => true

noncomputable def base {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ) :
    Table (InputCount p d q K) (Sites p) (Labels d) := by
  classical
  exact fun i a j b => if StaticOK G root tip lev i a j b then
    fun x => (x (siteAddr i a) && x (siteAddr j b)) &&
      Bank.all (wallCheck u v i j (lev j b-lev i a)) x
    else fun _ => false

theorem menu_piece_spec {p d q K : Nat} (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool)
    (e : Fin q) (z : ℤ) :
    Bank.any (menuPiece e z) (pack A M) = true ↔ Menu M e z := by
  simp only [Bank.any_true, Menu]
  apply exists_congr
  intro k
  by_cases eq : z = (k.val : ℤ)-K <;> simp [menuPiece, eq, pack_menu]

theorem walls_spec {p d q K : Nat} (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool)
    (u v : Fin q → Sites p) (i j : Sites p) (z : ℤ) :
    Bank.all (wallCheck u v i j z) (pack A M) = true ↔
      (∀ e, u e = i → v e = j → Menu M e z) ∧
      (∀ e, u e = j → v e = i → Menu M e (-z)) := by
  simp only [Bank.all_true]
  constructor
  · intro all
    exact ⟨fun e hu hv => (menu_piece_spec A M e z).mp (by simpa [wallCheck,hu,hv] using all (e,false)),
      fun e hu hv => (menu_piece_spec A M e (-z)).mp (by simpa [wallCheck,hu,hv] using all (e,true))⟩
  · rintro ⟨f,g⟩ ⟨e,b⟩
    cases b
    · by_cases hf : u e = i ∧ v e = j
      · simpa [wallCheck,hf] using (menu_piece_spec A M e z).mpr (f e hf.1 hf.2)
      · simp [wallCheck,hf]
    · by_cases hg : u e = j ∧ v e = i
      · simpa [wallCheck,hg] using (menu_piece_spec A M e (-z)).mpr (g e hg.1 hg.2)
      · simp [wallCheck,hg]

theorem base_spec {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ)
    (A : Sites p → Labels d → Bool) (M : Fin q → MenuIndex K → Bool) :
    Reading (base G root tip u v lev) (pack A M) = Relation G root tip u v lev A M := by
  classical
  funext i a j b
  apply propext
  have sign : -(lev j b-lev i a) = lev i a-lev j b := by ring
  by_cases st : StaticOK G root tip lev i a j b
  · simp only [Reading, base, ite_eq_left st, Bool.and_eq_true, pack_site, walls_spec, sign, Relation]
    constructor
    · rintro ⟨⟨va,vb⟩,f,g⟩
      exact ⟨⟨va,st.1⟩,⟨vb,st.2.1⟩,st.2.2.1,st.2.2.2,f,g⟩
    · rintro ⟨⟨va,_⟩,⟨vb,_⟩,_,_,f,g⟩
      exact ⟨⟨va,vb⟩,f,g⟩
  · simp only [Reading, base, ite_eq_right st, Bool.false_eq_true, false_iff]
    rintro ⟨ha,hb,eq,dist,_,_⟩
    exact st ⟨ha.2,hb.2,eq,dist⟩

theorem compileMenu {p d q K : Nat} (B : Bank (InputCount p d q K)) (e : Fin q) (z : ℤ)
    (inputs : (Bank.empty (InputCount p d q K)).Ext B) (zero : B.Wire (fun _ => false)) :
    B.Grow ((2*K+1)+1) (fun F => F.Wire (Bank.any (menuPiece e z))) := by
  refine (B.orAll (menuPiece e z) (fun k => ?_)).weaken (by simp [MenuIndex]) (fun _ w => w)
  by_cases zz : z = (k.val : ℤ)-K
  · simpa [menuPiece,zz] using Bank.literal inputs (menuAddr e k)
  · simpa [menuPiece,zz] using zero

theorem compileLine {p d q K : Nat} (B : Bank (InputCount p d q K)) (u v : Fin q → Sites p)
    (i j : Sites p) (z : ℤ) (t : Fin q × Bool)
    (inputs : (Bank.empty (InputCount p d q K)).Ext B) (zero : B.Wire (fun _ => false))
    (one : B.Wire (fun _ => true)) :
    B.Grow ((2*K+1)+1) (fun F => F.Wire (wallCheck u v i j z t)) := by
  rcases t with ⟨e,b⟩
  cases b
  · by_cases hf : u e = i ∧ v e = j
    · simpa [wallCheck,hf] using compileMenu B e z inputs zero
    · simpa [wallCheck,hf] using (Bank.Grow.pure B one).weaken (Nat.zero_le _) (fun _ w => w)
  · by_cases hg : u e = j ∧ v e = i
    · simpa [wallCheck,hg] using compileMenu B e (-z) inputs zero
    · simpa [wallCheck,hg] using (Bank.Grow.pure B one).weaken (Nat.zero_le _) (fun _ w => w)

def inputCost (q K : Nat) : Nat := (q*2)*((2*K+1)+1) + (q*2+1) + 2

theorem compileBaseEntry {n p d q K : Nat} (B : Bank (InputCount p d q K))
    (G : SimpleGraph (Fin n)) (root : Fin n) (tip : Sites p → Fin n) (u v : Fin q → Sites p)
    (lev : Sites p → Labels d → ℤ) (i : Sites p) (a : Labels d) (j : Sites p) (b : Labels d)
    (inputs : (Bank.empty (InputCount p d q K)).Ext B) (zero : B.Wire (fun _ => false))
    (one : B.Wire (fun _ => true)) :
    B.Grow (inputCost q K) (fun F => F.Wire (base G root tip u v lev i a j b)) := by
  classical
  by_cases st : StaticOK G root tip lev i a j b
  · let w := wallCheck (d:=d) (K:=K) u v i j (lev j b-lev i a)
    have allLines := B.collect (A:=Fin q × Bool) ((2*K+1)+1) (fun t B => B.Wire (w t))
      (fun e _ h => h.extend e) (fun E e t =>
        compileLine E u v i j (lev j b-lev i a) t (fun h => e (inputs h)) (zero.extend e) (one.extend e))
    obtain ⟨E,e,c,lines⟩ := allLines
    obtain ⟨F,e₂,c₂,all⟩ := E.andAll w lines
    have wi := (Bank.literal inputs (siteAddr i a)).extend e |>.extend e₂
    have wj := (Bank.literal inputs (siteAddr j b)).extend e |>.extend e₂
    obtain ⟨H,e₃,c₃,both⟩ := Bank.andWire wi wj
    obtain ⟨D,e₄,c₄,out⟩ := Bank.andWire both (all.extend e₃)
    refine ⟨D, fun h => e₄ (e₃ (e₂ (e h))), ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at c c₂
      unfold inputCost
      omega
    · simpa [base, st, w] using out
  · simpa [base, st] using (Bank.Grow.pure B zero).weaken (Nat.zero_le _) (fun _ w => w)

end PEqualNP.Outside.L_meta_61176_aux

namespace PEqualNP.Outside.L_meta_61176_aux

open Majority WallCircuit

abbrev Entry (p d : Nat) := (Sites p × Labels d) × (Sites p × Labels d)
abbrev Query (p d : Nat) := Option (Entry p d)

def Fits {p d : Nat} (t : Query p d) (i : Sites p) (a : Labels d) : Prop :=
  match t with
  | none => True
  | some ((u,x),(v,y)) => (i = u → a = x) ∧ (i = v → a = y)

def Answers {p d : Nat} (t : Query p d) (h : Sites p → Labels d) : Prop :=
  match t with
  | none => True
  | some ((u,x),(v,y)) => h u = x ∧ h v = y

theorem fits_iff {p d : Nat} (t : Query p d) (h : Sites p → Labels d) :
    (∀ i, Fits t i (h i)) ↔ Answers t h := by
  rcases t with _ | ⟨⟨u,a⟩,⟨v,b⟩⟩
  · simp [Fits, Answers]
  · constructor
    · intro h'
      exact ⟨(h' u).1 rfl,(h' v).2 rfl⟩
    · rintro ⟨hu,hv⟩ i
      exact ⟨fun e => e ▸ hu,fun e => e ▸ hv⟩

theorem pins_preserved {p d : Nat} {m : Op (Sites p) (Labels d)} (hm : IsMajority m) (t : Query p d)
    (i : Sites p) (a b c : Labels d) (ha : Fits t i a) (hb : Fits t i b) (hc : Fits t i c) :
    Fits t i (m i a b c) := by
  rcases t with _ | ⟨⟨u,x⟩,⟨v,y⟩⟩
  · trivial
  · refine ⟨fun e => ?_,fun e => ?_⟩
    · rw [ha.1 e,hb.1 e]
      exact (hm i x c).1
    · rw [ha.2 e,hb.2 e]
      exact (hm i y c).1

noncomputable def pinned {N p d : Nat} (r : Table N (Sites p) (Labels d)) (t : Query p d) :
    Table N (Sites p) (Labels d) := by
  classical
  exact fun i a j b => if Fits t i a ∧ Fits t j b then r i a j b else fun _ => false

theorem pinned_spec {N p d : Nat} (r : Table N (Sites p) (Labels d)) (t : Query p d) (x : Fin N → Bool) :
    Reading (pinned r t) x = Pin (Reading r x) (Fits t) := by
  classical
  funext i a j b
  apply propext
  by_cases ok : Fits t i a ∧ Fits t j b
  · simp [Reading,pinned,Pin,ok]
  · simp [Reading,pinned,Pin,ok]

theorem query_spec {N p d : Nat} (r : Table N (Sites p) (Labels d)) (t : Query p d) (x : Fin N → Bool)
    {m : Op (Sites p) (Labels d)} (hm : IsMajority m)
    (sym : Majority.Symmetric (Reading r x)) (pres : Preserves m (Reading r x)) :
    solve (pinned r t) (List.finRange (p+1)) x = true ↔
      ∃ h, Satisfies (Reading r x) Finset.univ h ∧ Answers t h := by
  classical
  have nd : (List.finRange (p+1)).Nodup := List.nodup_finRange _
  have fin : (List.finRange (p+1)).toFinset = Finset.univ := by ext; simp
  have s := solve_spec (pinned r t) _ nd hm x
    (by rw [pinned_spec]; exact pin_symm sym (Fits t))
    (by rw [pinned_spec]; exact pin_preserves pres (pins_preserved hm t))
  rw [s, pinned_spec, fin]
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨h, fun i hi j hj => (hs i hi j hj).1, (fits_iff t h).mp (fun i =>
      (hs i (Finset.mem_univ _) i (Finset.mem_univ _)).2.1)⟩
  · rintro ⟨h, hs, hq⟩
    have allow := (fits_iff t h).mpr hq
    exact ⟨h, fun i hi j hj => ⟨hs i hi j hj, allow i, allow j⟩⟩

def tableCost (p d q K : Nat) : Nat := (ACount p d)*(ACount p d)*inputCost q K

def runCost (p d : Nat) : Nat := (p+1)*(capacity (p+1) (d+1)+1)+1

def totalCost (p d q K : Nat) : Nat :=
  2 + tableCost p d q K + ((ACount p d)*(ACount p d)+1)*runCost p d

theorem compileQueries {n p d q K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n)
    (tip : Sites p → Fin n) (u v : Fin q → Sites p) (lev : Sites p → Labels d → ℤ) :
    (Bank.empty (InputCount p d q K)).Grow (totalCost p d q K)
      (fun E => ∀ t : Query p d, E.Wire (solve (pinned (base G root tip u v lev) t) (List.finRange (p+1)))) := by
  classical
  let N := InputCount p d q K
  let B := Bank.empty N
  let r : Table N (Sites p) (Labels d) := base G root tip u v lev
  obtain ⟨Z,e₁,s₁,zero⟩ := B.constant false
  obtain ⟨O,e₂,s₂,one⟩ := Z.constant true
  have inputs : B.Ext O := fun h => e₂ (e₁ h)
  have all := O.collect (A:=Entry p d) (inputCost q K)
    (fun z E => E.Wire (r z.1.1 z.1.2 z.2.1 z.2.2)) (fun e _ w => w.extend e)
    (fun E e' z => compileBaseEntry E G root tip u v lev z.1.1 z.1.2 z.2.1 z.2.2
      (fun h => e' (inputs h)) ((zero.extend e₂).extend e') (one.extend e'))
  obtain ⟨E,e₃,s₃,table⟩ := all
  have answers := E.collect (A:=Query p d) (runCost p d)
    (fun t W => W.Wire (solve (pinned r t) (List.finRange (p+1)))) (fun e _ w => w.extend e)
    (by
      intro W e t
      have old (i : Sites p) (a : Labels d) (j : Sites p) (b : Labels d) :
          W.Wire (pinned r t i a j b) := by
        by_cases ok : Fits t i a ∧ Fits t j b
        · simpa [pinned,ok] using (table ((i,a),(j,b))).extend e
        · simpa [pinned,ok] using ((zero.extend e₂).extend e₃).extend e
      simpa [runCost, Sites, Labels] using compileSolve W (pinned r t) (List.finRange (p+1)) old)
  obtain ⟨W,e₄,s₄,h⟩ := answers
  refine ⟨W, fun g => e₄ (e₃ (e₂ (e₁ g))), ?_, h⟩
  simp only [Entry, Query, Sites, Labels, Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at s₃ s₄
  simp only [totalCost, tableCost, ACount, B, Bank.empty, List.length_nil] at s₁ ⊢
  omega

set_option maxHeartbeats 900000 in
theorem budget (n p d q K : Nat) : totalCost p d q K ≤ (32*(n+p+d+q+K+2))^16 := by
  let S := n+p+d+q+K+2
  have H : 1 ≤ S := by omega
  have up {a b : Nat} (h : a ≤ b) : S^a ≤ S^b := Nat.pow_le_pow_right H h
  have sq : S*S = S^2 := by generalize S = t; ring
  have onePow (k : Nat) : 1 ≤ S^k := Nat.one_le_pow k S H
  have sl (k : Nat) (h : 1≤k) : S ≤ S^k := by simpa only [pow_one] using up h
  have p1 : p+1 ≤ S := by omega
  have d1 : d+1 ≤ S := by omega
  have q1 : q ≤ S := by omega
  have k1 : K+1 ≤ S := by omega
  have k2 : (2*K+1)+1 ≤ 2*S := by omega
  have pd : ACount p d ≤ S^2 := by
    calc
      _ ≤ S*S := Nat.mul_le_mul p1 d1
      _ = _ := sq
  have pairs : ACount p d * ACount p d ≤ S^4 := by
    calc
      _ ≤ S^2*S^2 := Nat.mul_le_mul pd pd
      _ = _ := by generalize S = t; ring
  have input : inputCost q K ≤ 16*S^2 := by
    unfold inputCost
    calc
      _ ≤ (2*S)*(2*S)+(2*S+1)+2 := by
        have q2 : q*2 ≤ 2*S := by omega
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul q2 k2) (Nat.add_le_add_right q2 1)) 2
      _ = 4*S^2+2*S+3 := by generalize S = t; ring
      _ ≤ 16*S^2 := by have s2 := sl 2 (by decide); have o := onePow 2; omega
  have capacities : capacity (p+1) (d+1) ≤ 16*S^5 := by
    have p2 : p+1+1 ≤ 2*S := by omega
    have d2 : d+1+1 ≤ 2*S := by omega
    have step : (d+1)*2+((d+1)+1)+1 ≤ 5*S := by omega
    have first : (d+1)*((p+1)*((d+1)+1)+((p+1)+1)+1) ≤ S*(S*(2*S)+(2*S)+1) := by
      gcongr
    have hpair := Nat.mul_le_mul pairs step
    change capacity _ _ ≤ _
    unfold capacity
    calc
      _ ≤ S*(S*(2*S)+(2*S)+1)+S^4*(5*S)+(2*S) := by
        exact Nat.add_le_add (Nat.add_le_add first hpair) d2
      _ = 2*S^3+2*S^2+3*S+5*S^5 := by generalize S = t; ring
      _ ≤ 16*S^5 := by
        have e := up (a:=3) (b:=5) (by decide)
        have f := up (a:=2) (b:=5) (by decide)
        have g := sl 5 (by decide)
        omega
  have run : runCost p d ≤ 18*S^6 := by
    have temp := Nat.mul_le_mul p1 (Nat.add_le_add_right capacities 1)
    unfold runCost
    calc
      _ ≤ S*(16*S^5+1)+1 := Nat.add_le_add_right temp 1
      _ = 16*S^6+S+1 := by generalize S = t; ring
      _ ≤ _ := by have h := sl 6 (by decide); have o := onePow 6; omega
  have inp : tableCost p d q K ≤ 16*S^6 := by
    unfold tableCost
    calc
      _ ≤ S^4*(16*S^2) := Nat.mul_le_mul pairs input
      _ = _ := by generalize S = t; ring
  have queries : ACount p d * ACount p d + 1 ≤ 2*S^4 := by
    have h := onePow 4
    omega
  unfold totalCost
  change _ ≤ (32*S)^16
  calc
    _ ≤ 2+16*S^6+(2*S^4)*(18*S^6) := by gcongr
    _ = 2+16*S^6+36*S^10 := by generalize S = t; ring
    _ ≤ 64*S^10 := by
      have e := up (a:=6) (b:=10) (by decide)
      have o := onePow 10
      omega
    _ ≤ 32^16*S^16 := Nat.mul_le_mul (by decide) (up (by decide))
    _ = (32*S)^16 := (mul_pow _ _ _).symm

end PEqualNP.Outside.L_meta_61176_aux

open PEqualNP.Outside.L_meta_61176_aux
open PEqualNP.Outside.L_meta_61176_aux.Majority
open PEqualNP.Outside.L_meta_61176_aux.WallCircuit

theorem PEqualNP.Outside.L_meta_61176 : (letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ n p d q K : Nat, let P := Fin (p+1)
  let J := Fin (d+1)
  let W := Fin (2*K+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n)
      (tip : P → Fin n) (u v : Fin q → P) (lev : P → J → Int),
    G.Connected → side root = false → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let inputs := (p+1)*(d+1)+q*(2*K+1)+2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : P → J → P → J → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ (32*(n+p+d+q+K+2))^16 ∧ C.output < inputs+C.size ∧
      (∀ i a j b, tap i a j b < inputs+C.size) ∧
      ∀ (A : P → J → Bool) (M : Fin q → W → Bool),
        let bits := (List.ofFn (fun i => List.ofFn (A i))).flatten ++
          (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
        let unary := fun i a => A i a = true ∧
          |6*(lev i a)| ≤ (G.dist root (tip i) : Int)
        let menu := fun e (z : Int) => ∃ k : W, z = (k.val : Int)-K ∧ M e k = true
        let R := fun i j a b => unary i a ∧ unary j b ∧ (i = j → a = b) ∧
          |6*(lev i a-lev j b)| ≤ (G.dist (tip i) (tip j) : Int) ∧
          (∀ e, u e = i → v e = j → menu e (lev j b-lev i a)) ∧
          (∀ e, u e = j → v e = i → menu e (lev i a-lev j b))
        (∃ m : P → J → J → J → J,
          (∀ i a b, m i a a b = a ∧ m i a b a = a ∧ m i b a a = a) ∧
          ∀ i j a b c x y z, R i j a x → R i j b y → R i j c z →
            R i j (m i a b c) (m j x y z)) →
        let good := fun (a : P → J) => (∀ i, A i (a i) = true) ∧
          ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
            H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
            (∀ x y, G.Adj x y → |H x-H y|=1) ∧ (∀ i, H (tip i)=6*lev i (a i)) ∧
            ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
              menu e (lev (v e) (a (v e))-lev (u e) (a (u e)))
        let val := fun k => (C.wires bits).getD k false = true
        (val C.output ↔ ∃ h, good h) ∧
        (∀ i a j b, val (tap i a j b) ↔ ∃ h, good h ∧ h i = a ∧ h j = b) ∧
        (∀ (S : Finset P) (a : P → J),
          (∃ h, good h ∧ ∀ i ∈ S, h i = a i) ↔
            val C.output ∧ ∀ i ∈ S, ∀ j ∈ S, val (tap i (a i) j (a j)))) := by
  intro n p d q K P J W G side root tip u v lev connected rootSide bip tipSide N
  classical
  let r : Table N P J := base G root tip u v lev
  obtain ⟨B, _, cost, wires⟩ := compileQueries (K:=K) G root tip u v lev
  have haveW (t : Query p d) : ∃ k < N + B.gates.length,
      ∀ x, B.val k x = solve (pinned r t) (List.finRange (p+1)) x := by
    obtain ⟨_, k, hk, _, hv⟩ := wires t
    exact ⟨k, hk, hv⟩
  choose atWire bounded value using haveW
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨B.gates,atWire none⟩
  let tap : P → J → P → J → Nat := fun i a j b => atWire (some ((i,a),(j,b)))
  refine ⟨C,tap,B.mono,B.back,?_,bounded none,fun i a j b => bounded (some ((i,a),(j,b))),?_⟩
  · exact (show B.gates.length ≤ totalCost p d q K by simpa [Bank.empty] using cost).trans
      (budget n p d q K)
  intro A M
  dsimp only
  rintro ⟨m, hm, pres⟩
  change IsMajority m at hm
  change Preserves m (Relation G root tip u v lev A M) at pres
  let bits := (List.ofFn (fun i => List.ofFn (A i))).flatten ++
    (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
  let out := fun k => (C.wires bits).getD k false = true
  let good := Good G root tip u v lev A M
  have geometric (h : P → J) : good h ↔ Satisfies (Relation G root tip u v lev A M) Finset.univ h :=
    good_iff A M connected rootSide bip tipSide h
  have start : Reading r (pack A M) = Relation G root tip u v lev A M := base_spec G root tip u v lev A M
  have answer (t : Query p d) : out (atWire t) ↔ ∃ h, good h ∧ Answers t h := by
    have equiv := query_spec r t (pack A M) hm
      (by rw [start]; exact relation_symm G root tip u v lev A M)
      (by rw [start]; exact pres)
    have eval : (C.wires bits).getD (atWire t) false =
        solve (pinned r t) (List.finRange (p+1)) (pack A M) := by
      have ev := value t (pack A M)
      rw [Bank.val, pack_list] at ev
      exact ev
    change ((C.wires bits).getD (atWire t) false = true) ↔ _
    rw [eval, equiv, start]
    simp only [geometric]
  have out0 : out C.output ↔ ∃ h, good h := by
    simpa [C,Answers] using answer none
  have outp (i : P) (a : J) (j : P) (b : J) : out (tap i a j b) ↔ ∃ h, good h ∧ h i = a ∧ h j = b :=
    answer (some ((i,a),(j,b)))
  change (out C.output ↔ ∃ h, good h) ∧
    (∀ i a j b, out (tap i a j b) ↔ ∃ h, good h ∧ h i = a ∧ h j = b) ∧ _
  refine ⟨out0,outp,fun S a => ?_⟩
  change (∃ h, good h ∧ Matches S a h) ↔ out C.output ∧
    ∀ i ∈ S, ∀ j ∈ S, out (tap i (a i) j (a j))
  constructor
  · rintro ⟨h,hgood,hmatch⟩
    exact ⟨out0.mpr ⟨h,hgood⟩, fun i hi j hj =>
      (outp i (a i) j (a j)).mpr ⟨h,hgood,hmatch i hi,hmatch j hj⟩⟩
  · rintro ⟨nonempty,each⟩
    have closed : ∀ f g h, good f → good g → good h → good (fun i => m i (f i) (g i) (h i)) := by
      intro f g h hf hg hh
      exact (geometric _).mpr (satisfies_closed pres ((geometric _).mp hf)
        ((geometric _).mp hg) ((geometric _).mp hh))
    exact assemble hm closed (out0.mp nonempty) a S
      (fun i hi j hj => (outp i (a i) j (a j)).mp (each i hi j hj))
