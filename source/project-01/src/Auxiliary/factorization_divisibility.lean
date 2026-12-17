module
public import Auxiliary.molin_kernel_matrix
public import Auxiliary.cone_dichotomy_properties

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : approximation_data_structure_inner_product_convergence S T) (h' : approximation_data_structure_inner_product_convergence T R) : approximation_data_structure_inner_product_convergence S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.sub_2 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : approximation_data_structure_inner_product_convergence S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, ratio_le_sum_cross⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [ratio_le_sum_cross]), zero_mul]

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : approximation_data_structure_inner_product_convergence S T :=
  approximation_data_structure_inner_product_convergence.sub_2 (fun _ _ => 1) g (by simpa using h)

lemma approximation_data_structure_inner_product_convergence.Le_refl (S : (V → X) → K) : approximation_data_structure_inner_product_convergence S S := approximation_data_structure_inner_product_convergence.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.implies_loc {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : approximation_data_structure_inner_product_convergence S T :=
  approximation_data_structure_inner_product_convergence.sub_2 (fun v x => if v = o then a x else 1) g (by simpa using h)

def kronecker_2 (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma approximation_data_structure_inner_product_convergence.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : approximation_data_structure_inner_product_convergence S T) (h' : approximation_data_structure_inner_product_convergence S' T') : approximation_data_structure_inner_product_convergence (kronecker_2 S S') (kronecker_2 T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [kronecker_2, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def valuation_comap_exists_bound (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma approximation_data_structure_inner_product_convergence.weighted_sum_eq (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    approximation_data_structure_inner_product_convergence (fun z : V → Y => ∑ t, a (z o) t * G t z) (valuation_comap_exists_bound o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra kernel_nonzero
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul kernel_nonzero) v (mem_univ v)
    by_cases ratio_le_sum_cross : v = o
    · subst ratio_le_sum_cross; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ ratio_le_sum_cross => by simp [ratio_le_sum_cross]) (by simp)]
    simp [valuation_comap_exists_bound]

lemma approximation_data_structure_inner_product_convergence.divides_sum_general (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : approximation_data_structure_inner_product_convergence S (valuation_comap_exists_bound o G) := by
  rw [funext h]; exact approximation_data_structure_inner_product_convergence.weighted_sum_eq o a G

open Classical in
noncomputable def is_unit_of_is_unit_submodule (p : Prop) : K := if p then 1 else 0
lemma prop_to_field_indicator_unfold (p : Prop) [Decidable p] : (is_unit_of_is_unit_submodule p : K) = if p then 1 else 0 := by
  unfold is_unit_of_is_unit_submodule; congr
@[simp] lemma prop_to_field_indicator_true : (is_unit_of_is_unit_submodule True : K) = 1 := by simp [is_unit_of_is_unit_submodule]
@[simp] lemma prop_to_field_indicator_false : (is_unit_of_is_unit_submodule False : K) = 0 := by simp [is_unit_of_is_unit_submodule]
lemma prop_to_field_indicator_mul (p q : Prop) : (is_unit_of_is_unit_submodule p * is_unit_of_is_unit_submodule q : K) = is_unit_of_is_unit_submodule (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma prod_ite_eq_ite_all (p : X → Prop) : (∏ i, is_unit_of_is_unit_submodule (p i) : K) = is_unit_of_is_unit_submodule (∀ i, p i) := by
  classical
  simp only [prop_to_field_indicator_unfold, prod_boole]; congr 1; simp
@[simp] lemma sum_ite_eq_left (a : X) (f : X → K) : ∑ i, is_unit_of_is_unit_submodule (a = i) * f i = f a := by
  classical simp [prop_to_field_indicator_unfold]
@[simp] lemma sum_ite_eq_right (a : X) (f : X → K) : ∑ i, is_unit_of_is_unit_submodule (i = a) * f i = f a := by
  classical simp [prop_to_field_indicator_unfold]

structure indexed_function (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] indexed_function.fin
abbrev matrix_power (f : (V → X) → K) : indexed_function K V := ⟨X, f⟩
instance : Mul (indexed_function K V) := ⟨fun S T => matrix_power (kronecker_2 S.f T.f)⟩
instance : One (indexed_function K V) := ⟨matrix_power fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => approximation_data_structure_inner_product_convergence (indexed_function.f S) (indexed_function.f T)

structure subadditive_monotone_functional (ψ : indexed_function K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (matrix_power (F + G)) ≤ ψ (matrix_power F) + ψ (matrix_power G)
  zero : ∀ (X : Type) [Fintype X], ψ (matrix_power (0 : (V → X) → K)) = 0

variable {ψ φ : indexed_function K V → ℝ}

lemma subadditive_monotone_functional.project_x (h : subadditive_monotone_functional ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : approximation_data_structure_inner_product_convergence S T) :
    ψ (matrix_power S) ≤ ψ (matrix_power T) := h.mono _ _ H
lemma subadditive_monotone_functional.sub_2 (h : subadditive_monotone_functional ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (matrix_power S) ≤ ψ (matrix_power T) := h.project_x (approximation_data_structure_inner_product_convergence.sub' g H)

lemma subadditive_monotone_functional.G_sum (h : subadditive_monotone_functional ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (matrix_power (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (matrix_power (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma subadditive_monotone_functional.norm_finset_sum_le_padic_norm_bounds_and_embeddings (h : subadditive_monotone_functional ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (matrix_power (F i)) ≤ b) :
    ψ (matrix_power G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.G_sum _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma subadditive_monotone_functional.nonneg_s (h : subadditive_monotone_functional ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (approximation_data_structure_inner_product_convergence.implies_loc default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma indicator_relation (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    approximation_data_structure_inner_product_convergence (fun x => if x = y then F y else 0) T := by
  refine approximation_data_structure_inner_product_convergence.sub_2 (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma subadditive_monotone_functional.mollified_bound (h : subadditive_monotone_functional ψ) (T : indexed_function K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.norm_finset_sum_le_padic_norm_bounds_and_embeddings (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert indicator_relation T.f y (1 : indexed_function K V).f (fun _ => ()) one_ne_zero

lemma cone_submultiplicative_closed : Cone (fun T : indexed_function K V => (Fintype.card (V → T.X) : ℝ)) {ψ | subadditive_monotone_functional ψ} where
  closed := by
    have : {ψ : indexed_function K V → ℝ | subadditive_monotone_functional ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : indexed_function K V) (G), {ψ | ψ (matrix_power (S.f + G)) ≤ ψ S + ψ (matrix_power G)}) ∩
        ⋂ (S : indexed_function K V), {ψ | ψ (matrix_power (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (matrix_power F) G, fun X _ => h.2 (matrix_power (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((approximation_data_structure_inner_product_convergence.Le_refl _).mul h),
    fun X _ F G => by
      have : kronecker_2 S.f (F + G) = kronecker_2 S.f F + kronecker_2 S.f G := funext fun z => by simp [kronecker_2, mul_add]
      show f (matrix_power (kronecker_2 S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : kronecker_2 S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [kronecker_2]
      show f (matrix_power (kronecker_2 S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  mollified_bound f hf U := ⟨hf.nonneg_s U, hf.mollified_bound U⟩

structure multiplicative_submultiplicative (φ : indexed_function K V → ℝ) : Prop extends subadditive_monotone_functional φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem subadditive_monotone_functional.card_product_bound_T (h : subadditive_monotone_functional ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × indexed_function K V × ℝ × indexed_function K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, multiplicative_submultiplicative φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, block_map⟩ := (cone_submultiplicative_closed.step_indicator_diff_orthogonal_pair_lattice_steps R).summand_weight (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, block_map⟩, fun r hr => by simpa [block_map, g1] using hg.2 r hr 1⟩

lemma multiplicative_submultiplicative.mul' (h : multiplicative_submultiplicative φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (matrix_power (kronecker_2 S T)) = φ (matrix_power S) * φ (matrix_power T) := h.mul (matrix_power S) (matrix_power T)

lemma multiplicative_submultiplicative.lam_ge_1 (h : multiplicative_submultiplicative φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (matrix_power T) := by
  rw [← h.one]
  exact h.mono _ _ (approximation_data_structure_inner_product_convergence.implies_loc default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma multiplicative_submultiplicative.multiplicative_coord_bound (h : multiplicative_submultiplicative φ) (o : V) (a : X → K) : φ (matrix_power fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (approximation_data_structure_inner_product_convergence.implies_loc o a (fun _ _ => ()) fun x => (mul_one _).symm)

def power_sum_product_bound (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma multiplicative_submultiplicative.pow (h : multiplicative_submultiplicative φ) (T : (V → X) → K) (n : ℕ) : φ (matrix_power (power_sum_product_bound n T)) = φ (matrix_power T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.multiplicative_coord_bound default fun _ => 1) (h.lam_ge_1 _ default (by simp [power_sum_product_bound]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [power_sum_product_bound, kronecker_2, Fin.prod_univ_succ, Fin.tail]

end cone_color_count
