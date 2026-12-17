import Proofs.valuation_ring_axiom_levels
import Proofs.valuation_ring_extension_4

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open Polynomial CategoryTheory AlgebraicGeometry smooth_proper_integral_curve
open scoped Classical Polynomial.Bivariate

namespace integrality_stalk_subring

section
variable {F : Type} [Field F] {C C' : Subring F} {x x' : F}

theorem vanishing_at_product (h : is_unit_in_subring_valuation_ring_axioms C x) (h' : is_unit_in_subring_valuation_ring_axioms C x') : is_unit_in_subring_valuation_ring_axioms C (x * x') :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem denominator_inv (h : is_unit_in_subring_valuation_ring_axioms C x) : is_unit_in_subring_valuation_ring_axioms C x⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem vanishing_at_power (h : is_unit_in_subring_valuation_ring_axioms C x) (n : ℕ) : is_unit_in_subring_valuation_ring_axioms C (x ^ n) :=
  ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

theorem denominator_mono (h : is_unit_in_subring_valuation_ring_axioms C x) (le : C ≤ C') : is_unit_in_subring_valuation_ring_axioms C' x := ⟨h.1, le h.2.1, le h.2.2⟩

theorem unit_smul_right_equiv (h : is_unit_in_subring_valuation_ring_axioms C (x * x')) (a : x ∈ C) (a' : x' ∈ C) : is_unit_in_subring_valuation_ring_axioms C x' := by
  have := mul_ne_zero_iff.1 h.1
  refine ⟨this.2, a', ?_⟩
  have e : x'⁻¹ = x * (x * x')⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ this.1]
  rw [e]
  exact mul_mem a h.2.2

variable (M : proper_integral_group_object_etale_derivations_galois_spectrum F) {y : M.X} {f : M.X.functionField}

theorem mem_R_iff_zero : f ∈ stalk_image_subring y ↔ M.ι f ∈ M.computable_with_exp_bound y :=
  ⟨fun h => ⟨f, h, rfl⟩, fun ⟨_, h, e⟩ => M.ι.injective e ▸ h⟩

theorem membership_iff_integrality : regular_and_invertible y f ↔ is_unit_in_subring_valuation_ring_axioms (M.computable_with_exp_bound y) (M.ι f) := by
  rw [regular_and_invertible, is_unit_in_subring_valuation_ring_axioms, mem_R_iff_zero M, mem_R_iff_zero M, map_inv₀, _root_.map_ne_zero]

theorem unit_exists_in_ring {ι : Type} (s : Finset ι) (w : ι → F) (h : ∀ i ∈ s, w i ∈ M.computable_with_exp_bound y) (e : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, is_unit_in_subring_valuation_ring_axioms (M.computable_with_exp_bound y) (w i) := by
  have : ∀ i, ∃ a : M.X.presheaf.stalk y, i ∈ s → M.ι (algebraMap _ _ a) = w i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨_, ⟨a, rfl⟩, e⟩ := h i hi
      exact ⟨a, fun _ => e⟩
    · exact ⟨0, fun t => (hi t).elim⟩
  choose a ha using this
  have e' : ∑ i ∈ s, a i = 1 := derivation_interpolation_data.function_field_stalk_valuation.degree_index_injective y (M.ι.injective (by
    rw [map_sum, map_sum, map_one, map_one, ← e]
    exact Finset.sum_congr rfl ha))
  obtain ⟨i, hi, u⟩ := IsLocalRing.exists_of_isUnit_sum (e' ▸ isUnit_one : IsUnit (∑ i ∈ s, a i))
  exact ⟨i, hi, ha i hi ▸ (membership_iff_integrality M).1 ((derivation_interpolation_data.function_field_stalk_valuation.stalk_function_field_unit_iff _).2 u)⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → valuation_derivation_degree.V.place_type_measure_minkowski_constructions K L} {d : Derivation K L L}
  {k : ℕ} {A : extended_polynomial_valuation_conditions Q d k}

theorem val_poly_in_subring (c : reduction_problem_data K L m) {C : Subring L} (p : K[X][Y]) (h : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (hφ : c.φ ∈ C) (hz : c.z ∈ C) : c.val p ∈ C := by
  rw [reduction_problem_data.val, p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem hz _)
  rw [Algebra.smul_def]
  exact mul_mem (h i j) (pow_mem hφ _)

theorem division_in_ring (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m) {R : Subring K} {x : L} (h : span_over_subring R Δ.e x) (b : Bool) :
    x / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (algebra_map_mem_gen (ha i)) (mem_gen_of_mem_set ⟨i, rfl⟩)

theorem clear (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m) {R : Subring K} {b : Bool} (h : span_over_subring R Δ.e (Δ.u b)) (h0 : Δ.u b ≠ 0) {β : L}
    (hβ : β ∈ Δ.ring R b) : ∃ N : ℕ, ∀ b', β * (Δ.u b / Δ.u b') ^ N ∈ Δ.ring R b' := by
  have t := division_in_ring Δ h
  induction hβ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact algebra_map_mem_gen ha⟩
    · exact ⟨1, fun b' => by rw [pow_one, div_mul_div_cancel₀ h0]; exact mem_gen_of_mem_set ⟨i, rfl⟩⟩
  | zero => exact ⟨0, fun b' => by rw [zero_mul]; exact zero_mem _⟩
  | one => exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert add_mem (mul_mem (hn b') (pow_mem (t b') n')) (mul_mem (hn' b') (pow_mem (t b') n)) using 1
    ring
  | neg x _ hx => exact hx.imp fun n hn b' => by rw [neg_mul]; exact neg_mem (hn b')
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert mul_mem (hn b') (hn' b') using 1
    ring

variable (S : lifting_data_valuation_ring_axioms A) {l : L} {g : S.X.X → S.X.X.functionField} (hg : S.canonical_table_structure l g fun c => c.log_of_bounded Q d)
  {j : Fin A.n} (hj : j ∈ A.J)

include hj in
theorem membership_iff_val_bound {b : Bool} {y : S.X.X} : y ∈ S.U j b ↔ (A.Δ j).ring (witt_bilinear_form A.ρ j) b ≤ S.X.computable_with_exp_bound y :=
  ((S.local_deriv_bound j hj).2.1 b).2.2.2 y

include hj in
theorem exists_branch_containing_element {y : S.X.X} (h : S.π y ∈ S.V j) : ∃ b, y ∈ S.U j b := by
  have : y ∈ S.π ⁻¹ᵁ S.V j := h
  rw [(S.local_deriv_bound j hj).2.2] at this
  exact (TopologicalSpace.Opens.mem_sup.1 this).elim (fun t => ⟨_, t⟩) fun t => ⟨_, t⟩

include hg hj

theorem unit_ratio_nonvanishing {b : Bool} {y : S.X.X} (hy : y ∈ S.U j b) :
    is_unit_in_subring_valuation_ring_axioms (S.X.computable_with_exp_bound y) ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k) ∧ l ≠ 0 ∧ S.X.ι (g y) ≠ 0 ∧ (A.Δ j).u b ≠ 0 := by
  have le := (membership_iff_val_bound S hj).1 hy
  have G := A.good j hj
  obtain ⟨β, hβ, e⟩ := G.cover b
  have frame_derivative_formula : ∀ c ∈ (A.Δ j).torsor_construction b, c.φ ∈ S.X.computable_with_exp_bound y ∧ c.z ∈ S.X.computable_with_exp_bound y ∧ c.val c.h ∈ S.X.computable_with_exp_bound y := fun c hc => by
    obtain ⟨e1, gc, hz, -⟩ := G.local_deriv_bound b c hc
    have hφ : c.φ ∈ S.X.computable_with_exp_bound y := e1 ▸ le (G.mem b).2
    exact ⟨hφ, le hz, val_poly_in_subring c _ (fun i i' => le (algebra_map_mem_gen (gc.coeff i i').2)) hφ (le hz)⟩
  obtain ⟨c, hc, u⟩ := unit_exists_in_ring S.X _ _ (fun c hc => mul_mem (le (hβ c)) (frame_derivative_formula c hc).2.2) e
  have u' := unit_smul_right_equiv u (le (hβ c)) (frame_derivative_formula c hc).2.2
  have lc : c.ring (witt_bilinear_form A.ρ j) ≤ S.X.computable_with_exp_bound y := gen_le_iff.2 ⟨fun a ha => le (algebra_map_mem_gen ha), by
    rintro _ (rfl | rfl | rfl)
    exacts [(frame_derivative_formula c hc).1, (frame_derivative_formula c hc).2.1, u'.2.2]⟩
  have u1 := hg j hj b c hc y lc
  have primrec_snd_unpair := denominator_mono (G.local_deriv_bound b c hc).2.2.2.2 lc
  have n1 := div_ne_zero_iff.1 u1.1
  have shift_two_2 := mul_ne_zero_iff.1 n1.1
  refine ⟨?_, shift_two_2.1, shift_two_2.2, (div_ne_zero_iff.1 primrec_snd_unpair.1).1⟩
  convert vanishing_at_product primrec_snd_unpair (denominator_inv (vanishing_at_power u1 k)) using 1
  rw [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero _ n1.2)]

theorem unit_ratio_is_in_image (b : Bool) : ∃ w, S.X.ι w = (A.Δ j).u b / l ^ k := by
  obtain ⟨⟨-, ⟨w, -, e⟩, -⟩, -, n, -⟩ := unit_ratio_nonvanishing S hg hj ((S.local_deriv_bound j hj).2.1 b).2.1
  refine ⟨w * g (genericPoint _) ^ k, ?_⟩
  rw [map_mul, map_pow, e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ n)]

omit hj

theorem composition_is_well_behaved (hk : 0 < k) : integral_closeness_condition S.π g := by
  intro O y hO
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := exists_branch_containing_element S hj hV
  obtain ⟨hU, hη, hA, -⟩ := (S.local_deriv_bound j hj).2.1 b
  obtain ⟨a, unit_submodule, def_delta_applied_term⟩ := hU.exists_basicOpen_le ⟨y, hO⟩ hy
  obtain ⟨w, hw⟩ := unit_ratio_is_in_image S hg hj b
  let β : S.X.X.functionField := S.X.X.presheaf.germ _ _ hη a
  have hβ : S.X.ι β ∈ (A.Δ j).ring (witt_bilinear_form A.ρ j) b := by
    have : S.X.ι β ∈ S.X.ι '' degree_submodule (S.U j b) := ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    rwa [hA] at this
  have key : ∀ z ∈ S.U j b, is_unit_in_subring_valuation_ring_axioms (S.X.computable_with_exp_bound z) (S.X.ι β) ↔ z ∈ S.X.X.basicOpen a := fun z hz => by
    rw [← membership_iff_integrality, Scheme.mem_basicOpen _ a z hz, ← derivation_interpolation_data.function_field_stalk_valuation.stalk_function_field_unit_iff,
      derivation_interpolation_data.function_field_stalk_valuation.stalk_to_function_field_germ_compat hz hη]
  have hu := ((A.good j hj).mem b).1
  obtain ⟨N, hN⟩ := clear _ hu (unit_ratio_nonvanishing S hg hj hy).2.2.2 hβ
  have e : ∀ z, S.X.ι (β * w ^ (N + 1) / g z ^ (k * (N + 1))) =
      ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hw, pow_mul, mul_div_assoc, ← div_pow, div_div, ← mul_pow, mul_comm]
  refine ⟨k * (N + 1), by positivity, S.V j, β * w ^ (N + 1), hV, ?_, fun z hz => ?_⟩
  · rw [membership_iff_integrality, e]
    exact vanishing_at_product (vanishing_at_power (unit_ratio_nonvanishing S hg hj hy).1 _) ((key y hy).2 def_delta_applied_term)
  obtain ⟨b', hz⟩ := exists_branch_containing_element S hj hz
  obtain ⟨u, -, -, n⟩ := unit_ratio_nonvanishing S hg hj hz
  have le := (membership_iff_val_bound S hj).1 hz
  have e' : ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β =
      ((A.Δ j).u b' / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * (S.X.ι β * ((A.Δ j).u b / (A.Δ j).u b') ^ N) *
        ((A.Δ j).u b / (A.Δ j).u b') := by
    rw [← div_mul_div_cancel₀ n (a := (A.Δ j).u b) (c := (l * S.X.ι (g z)) ^ k), mul_pow]
    generalize (A.Δ j).u b / (A.Δ j).u b' = t
    generalize (A.Δ j).u b' / (l * S.X.ι (g z)) ^ k = t'
    ring
  have m1 := mul_mem (pow_mem u.2.1 (N + 1)) (le (hN b'))
  have double_poly_map := le (division_in_ring _ hu b')
  rw [mem_R_iff_zero, membership_iff_integrality, e]
  refine ⟨e' ▸ mul_mem m1 double_poly_map, fun hs => ?_⟩
  have projected_coordinate := unit_smul_right_equiv (e' ▸ hs) m1 double_poly_map
  have map_to_V : z ∈ S.U j b := (membership_iff_val_bound S hj).2 (gen_le_iff.2 ⟨fun a ha => le (algebra_map_mem_gen ha), by
    rintro _ ⟨i, rfl⟩
    have := mul_mem (le (mem_gen_of_mem_set ⟨i, rfl⟩)) projected_coordinate.2.2
    rwa [inv_div, div_mul_div_cancel₀ n] at this⟩)
  exact unit_submodule ((key z map_to_V).1 (unit_smul_right_equiv hs (pow_mem (unit_ratio_nonvanishing S hg hj map_to_V).1.2.1 _) ((membership_iff_val_bound S hj).1 map_to_V hβ)))

theorem exists_finite_decomposition : ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), good_frame_structure_algebraic_number_theory_minkowski g s r k := by
  obtain ⟨j₀, h₀, -⟩ := S.cover (S.π (genericPoint _))
  have r₀ : algebraMap K L (A.r j₀) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j₀ h₀).2
  choose w hw using fun x : A.J × Bool => unit_ratio_is_in_image S hg x.1.2 x.2
  have : ∀ x : A.J × Bool, ∃ r, S.X.ι r = algebraMap K L (A.r x.1) / algebraMap K L (A.r j₀) := fun x => by
    obtain ⟨r, -, e⟩ := (membership_iff_val_bound S h₀).1 ((S.local_deriv_bound j₀ h₀).2.1 false).2.1 (algebra_map_mem_gen (A.glue j₀ h₀ _ x.1.2).1)
    exact ⟨r, e.trans (map_div₀ _ _ _)⟩
  choose r hr using this
  let τ := (Fintype.equivFin (A.J × Bool)).symm
  refine ⟨_, _, fun i => r (τ i) * w (τ i), fun i => r (τ i), fun y => ?_⟩
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := exists_branch_containing_element S hj hV
  obtain ⟨u, n1, shift_two_2, degree_triple⟩ := unit_ratio_nonvanishing S hg hj hy
  have le := (membership_iff_val_bound S hj).1 hy
  have rj : algebraMap K L (A.r j) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j hj).2
  let x : A.J × Bool := (⟨j, hj⟩, b)
  have e1 : ∀ x', S.X.ι ((r x * w x)⁻¹ * (r x' * w x')) = ((A.r x'.1 / A.r j) • (A.Δ x'.1).u x'.2) / (A.Δ j).u b := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, Algebra.smul_def, map_div₀, x]
    field_simp
  have e2 : ∀ x', S.X.ι ((r x * w x)⁻¹ * g y ^ k * r x') =
      ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k)⁻¹ * algebraMap K L (A.r x'.1 / A.r j) := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, map_pow, map_div₀, x, mul_pow]
    field_simp
  refine ⟨(r x * w x)⁻¹, ⟨fun i => ?_, τ.symm x, ?_⟩, fun i => ?_, τ.symm x, ?_⟩
  · rw [mem_R_iff_zero, e1]
    exact le (division_in_ring _ ((A.glue j hj _ (τ i).1.2).2.2 _) b)
  · rw [membership_iff_integrality, e1, τ.apply_symm_apply, div_self (A.ne j hj).2, one_smul, div_self degree_triple]
    exact ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rw [mem_R_iff_zero, e2]
    exact mul_mem u.2.2 (le (algebra_map_mem_gen (A.glue j hj _ (τ i).1.2).1))
  · rw [membership_iff_integrality, e2, τ.apply_symm_apply, div_self (A.ne j hj).2, map_one, mul_one]
    exact denominator_inv u

end integrality_stalk_subring

theorem main_implication_valuation_ring_axioms_3 (_h : condition_level_2_valuation_ring_axioms) : bounded_factorization_property_valuation_ring_axioms := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hk _ _ hg =>
  ⟨integrality_stalk_subring.composition_is_well_behaved S hg hk, integrality_stalk_subring.exists_finite_decomposition S hg⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
