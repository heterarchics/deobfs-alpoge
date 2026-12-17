module
public import Auxiliary.molin_kernel_matrix
public import Auxiliary.cone_multiplicative_extension

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : approximation_data_structure_inner_product_convergence S T) (h' : approximation_data_structure_inner_product_convergence T R) : approximation_data_structure_inner_product_convergence S R := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp_rw [hA, hB, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.sub_2 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : approximation_data_structure_inner_product_convergence S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, Finset.prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : approximation_data_structure_inner_product_convergence S T := by
  exact approximation_data_structure_inner_product_convergence.sub_2 (fun _ _ => 1) g fun x => by simp [h]

lemma approximation_data_structure_inner_product_convergence.identity_2 (S : (V → X) → K) : approximation_data_structure_inner_product_convergence S S := by
  exact approximation_data_structure_inner_product_convergence.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.unit_avoidance_subset {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : approximation_data_structure_inner_product_convergence S T := by
  exact approximation_data_structure_inner_product_convergence.sub_2 (fun v x => if v = o then a x else 1) g fun x => by simp [h]

def proj_second_component (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma approximation_data_structure_inner_product_convergence.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : approximation_data_structure_inner_product_convergence S T) (h' : approximation_data_structure_inner_product_convergence S' T') : approximation_data_structure_inner_product_convergence (proj_second_component S S') (proj_second_component T T') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => ?_⟩
  rw [proj_second_component, hA, hB, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => X) fun _ => Y).symm
    _ _ fun p => ?_
  simp [proj_second_component, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib] <;> ring

def eval_at_o (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma approximation_data_structure_inner_product_convergence.weighted_sum_eq (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    approximation_data_structure_inner_product_convergence (fun z : V → Y => ∑ t, a (z o) t * G t z) (eval_at_o o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · have : Nonempty V := ⟨o⟩
    exact ⟨0, fun z => by simp⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra kernel_nonzero
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have boolean_component_weight := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul kernel_nonzero) v (Finset.mem_univ v)
    dsimp only at boolean_component_weight ⊢
    have hv' : w v = (if v = o then (w v).1 else t0, z v) :=
      Classical.byContradiction fun hc => boolean_component_weight (if_neg hc)
    rw [hv']
    by_cases hvo : v = o <;> simp [hvo]
  · dsimp only [eval_at_o]
    rw [Fintype.prod_eq_single o]
    · simp
    intro v boolean_component_weight
    simp [boolean_component_weight]

lemma approximation_data_structure_inner_product_convergence.factorization_sum_product_general (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : approximation_data_structure_inner_product_convergence S (eval_at_o o G) := by
  rw [funext h]
  exact approximation_data_structure_inner_product_convergence.weighted_sum_eq o a G

open Classical in
noncomputable def lift_equiv (p : Prop) : K := if p then 1 else 0
lemma indep_congr_x (p : Prop) [Decidable p] : (lift_equiv p : K) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [lift_equiv, hp]
@[simp] lemma prop_to_field_indicator_true : (lift_equiv True : K) = 1 := by
  simp [lift_equiv]
@[simp] lemma prop_to_field_indicator_false : (lift_equiv False : K) = 0 := by
  simp [lift_equiv]
lemma prop_to_field_indicator_mul (p q : Prop) : (lift_equiv p * lift_equiv q : K) = lift_equiv (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [lift_equiv, hp, hq]
lemma indicator_prod_eq_forall (p : X → Prop) : (∏ i, lift_equiv (p i) : K) = lift_equiv (∀ i, p i) := by
  classical
  simp [indep_congr_x, Fintype.prod_boole]
@[simp] lemma indicator_delta_left (a : X) (f : X → K) : ∑ i, lift_equiv (a = i) * f i = f a := by
  classical
  simp [indep_congr_x]
@[simp] lemma indicator_delta_right (a : X) (f : X → K) : ∑ i, lift_equiv (i = a) * f i = f a := by
  classical
  simp [indep_congr_x]

structure indexed_function (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] indexed_function.fin
abbrev mk_indexed_function (f : (V → X) → K) : indexed_function K V := ⟨X, f⟩
instance : Mul (indexed_function K V) := ⟨fun S T => mk_indexed_function (proj_second_component S.f T.f)⟩
instance : One (indexed_function K V) := ⟨mk_indexed_function fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => approximation_data_structure_inner_product_convergence (indexed_function.f S) (indexed_function.f T)

private lemma cone_mul_f (S T : indexed_function K V) : (S * T).f = proj_second_component S.f T.f := rfl
private lemma cone_one_f : (1 : indexed_function K V).f = fun _ => 1 := rfl

structure subadditive_monotone_functional (ψ : indexed_function K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (mk_indexed_function (F + G)) ≤ ψ (mk_indexed_function F) + ψ (mk_indexed_function G)
  zero : ∀ (X : Type) [Fintype X], ψ (mk_indexed_function (0 : (V → X) → K)) = 0

variable {ψ φ : indexed_function K V → ℝ}

lemma subadditive_monotone_functional.lift_zmod_equidistribution_approximation (h : subadditive_monotone_functional ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : approximation_data_structure_inner_product_convergence S T) :
    ψ (mk_indexed_function S) ≤ ψ (mk_indexed_function T) := by
  exact h.mono (mk_indexed_function S) (mk_indexed_function T) H
lemma subadditive_monotone_functional.sub_2 (h : subadditive_monotone_functional ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (mk_indexed_function S) ≤ ψ (mk_indexed_function T) := by
  exact h.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' g H)

lemma subadditive_monotone_functional.height_sum_le_bounded_arithmetic_instances_3 (h : subadditive_monotone_functional ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (mk_indexed_function (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (mk_indexed_function (F i)) := by
  classical
  refine Finset.induction_on s (by simpa using (h.zero X).le) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (h.add X _ _).trans (add_le_add le_rfl ih)

lemma subadditive_monotone_functional.sum_beta_bound (h : subadditive_monotone_functional ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (mk_indexed_function (F i)) ≤ b) :
    ψ (mk_indexed_function G) ≤ Fintype.card ι * b := by
  obtain rfl : G = ∑ i, F i := funext fun x => by simp [hG]
  exact (h.height_sum_le_bounded_arithmetic_instances_3 _ F).trans ((Finset.sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma subadditive_monotone_functional.s_nonneg (h : subadditive_monotone_functional ψ) (T) : 0 ≤ ψ T := by
  have := h.mono (mk_indexed_function (0 : (V → T.X) → K)) T
    (approximation_data_structure_inner_product_convergence.unit_avoidance_subset default (fun _ => 0) (fun _ x => x) fun x => by simp)
  rwa [h.zero] at this

open Classical in
lemma delta_cone_dominates (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    approximation_data_structure_inner_product_convergence (fun x => if x = y then F y else 0) T := by
  classical
  exact approximation_data_structure_inner_product_convergence.sub_2 (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, Finset.prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma subadditive_monotone_functional.extract_witness_from_existential_bounded_field_degree_framework (h : subadditive_monotone_functional ψ) (T : indexed_function K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.sum_beta_bound (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (delta_cone_dominates T.f y (fun _ : V → Unit => 1) (fun _ => ()) one_ne_zero)

lemma card_function_is_cone : Cone (fun T : indexed_function K V => (Fintype.card (V → T.X) : ℝ)) {ψ | subadditive_monotone_functional ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.s_nonneg U, hf.extract_witness_from_existential_bounded_field_degree_framework U⟩⟩
  · have e : {ψ : indexed_function K V → ℝ | subadditive_monotone_functional ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) :=
      Set.ext fun ψ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    simp only [Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ ?_) <;> repeat refine isClosed_iInter fun _ => ?_
    exacts [isClosed_le (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop),
      isClosed_eq (by fun_prop) (by fun_prop)]
  · intro f hf g hg
    refine ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h), ?_, ?_⟩
    · intro X _ F G
      simp only [Pi.add_apply]
      linarith [hf.add X F G, hg.add X F G]
    · intro X _
      simp [hf.zero, hg.zero]
  · intro f hf a ha
    refine ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha, ?_, ?_⟩
    · intro X _ F G
      exact (mul_le_mul_of_nonneg_left (hf.add X F G) ha).trans_eq (mul_add _ _ _)
    · intro X _
      simp [hf.zero]
  · intro f hf S
    refine ⟨fun U U' h => hf.mono _ _ (approximation_data_structure_inner_product_convergence.mul (approximation_data_structure_inner_product_convergence.identity_2 S.f) h), ?_, ?_⟩
    · intro X _ F G
      exact (hf.add _ (proj_second_component S.f F) (proj_second_component S.f G)).trans_eq'
        (congrArg (fun H => f (mk_indexed_function H)) (funext fun z => (mul_add _ _ _).symm))
    · intro X _
      exact (congrArg (fun H => f (mk_indexed_function H)) (funext fun z => mul_zero _)).trans (hf.zero _)
  · intro f hf S T U
    refine le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact approximation_data_structure_inner_product_convergence.sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => by simp only [cone_mul_f, proj_second_component]; ring
  · intro f hf S
    exact le_antisymm (hf.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ p => p.1) fun x => by simp [cone_mul_f, proj_second_component, cone_one_f]))
      (hf.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a, ())) fun x => by simp [cone_mul_f, proj_second_component, cone_one_f]))

structure multiplicative_submultiplicative (φ : indexed_function K V → ℝ) : Prop extends subadditive_monotone_functional φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem subadditive_monotone_functional.closure_transfer_across_spans (h : subadditive_monotone_functional ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × indexed_function K V × ℝ × indexed_function K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, multiplicative_submultiplicative φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, card_le_k⟩, h_coeff_eq_15, hm⟩ := (card_function_is_cone.predicate_monotone_in_radius_v2 R).summand_weight (f := ψ) ⟨h, hR⟩ h1
  refine ⟨φ, ⟨hφ, h_coeff_eq_15, hm⟩, fun r hr => ?_⟩
  simpa [card_function_is_cone.one φ hφ] using card_le_k r hr 1

lemma multiplicative_submultiplicative.mul' (h : multiplicative_submultiplicative φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (mk_indexed_function (proj_second_component S T)) = φ (mk_indexed_function S) * φ (mk_indexed_function T) := by
  exact h.mul (mk_indexed_function S) (mk_indexed_function T)

lemma multiplicative_submultiplicative.lam_ge_1 (h : multiplicative_submultiplicative φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (mk_indexed_function T) := by
  rw [← h.one]
  exact h.mono 1 (mk_indexed_function T) (approximation_data_structure_inner_product_convergence.unit_avoidance_subset (S := fun _ : V → Unit => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp [ht])

lemma multiplicative_submultiplicative.log_height_bound_by_absolute_values (h : multiplicative_submultiplicative φ) (o : V) (a : X → K) : φ (mk_indexed_function fun z : V → X => a (z o)) ≤ 1 := by
  exact (h.mono _ 1 (approximation_data_structure_inner_product_convergence.unit_avoidance_subset (T := fun _ : V → Unit => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def nat_poly_bound_growth_bound_predicates (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma multiplicative_submultiplicative.pow (h : multiplicative_submultiplicative φ) (T : (V → X) → K) (n : ℕ) : φ (mk_indexed_function (nat_poly_bound_growth_bound_predicates n T)) = φ (mk_indexed_function T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm ((h.mono _ 1 (approximation_data_structure_inner_product_convergence.sub' (T := fun _ : V → Unit => (1 : K)) (fun _ _ => ())
      fun x => by simp [nat_poly_bound_growth_bound_predicates])).trans h.one.le) (h.lam_ge_1 _ (fun _ => Fin.elim0) (by simp [nat_poly_bound_growth_bound_predicates]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    exact le_antisymm (h.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ z => (z 0, Fin.tail z)) fun z => by
      simp [nat_poly_bound_growth_bound_predicates, proj_second_component, Fin.prod_univ_succ, Fin.tail]))
      (h.mono _ _ (approximation_data_structure_inner_product_convergence.sub' (fun _ p => Fin.cons p.1 p.2) fun z => by
        simp [nat_poly_bound_growth_bound_predicates, proj_second_component, Fin.prod_univ_succ]))

end cone_color_count
