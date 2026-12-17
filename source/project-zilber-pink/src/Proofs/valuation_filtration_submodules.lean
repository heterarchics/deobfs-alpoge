module
public import Proofs.witt_vector_ideal_chain
public import Proofs.witt_vector_rename_weight

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace valuation_set_filtration_properties

section holds
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem filtered_module_monotone_in_threshold {x y : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem one_in_filtered_module_at_zero : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using mem_set_mul_pow_grade (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

theorem filtered_module_submultiplicative (x y : ℝ) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mem_set_mul_add_grade ha hb

theorem submodule_product_monotone_valuation_set_filtration_properties {M M' N N' : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem valuation_set_monotone_valuation_set_filtration_properties {x y : ℝ} (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := fun _ hQ => filtered_module_monotone_in_threshold hQ h

theorem product_in_module_valuation (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {x y : ℝ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (filtered_module_submultiplicative x y) h1

theorem product_in_module_valuation_symm (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {x y : ℝ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact product_in_module_valuation M hQ hP

theorem product_two_module_valuations (A B : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {x y : ℝ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hP : P ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ (A * B) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * (B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (filtered_module_submultiplicative x y) h1

theorem module_valuation_monotone (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {x y : ℝ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x)
    (h : x ≤ y) : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  submodule_product_monotone_valuation_set_filtration_properties le_rfl (valuation_set_monotone_valuation_set_filtration_properties h) hP

theorem finset_prod_valuation {α : Type} (S : Finset α) (f : α → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mem_set_mul_add_grade (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem product_valuation_module_bound {α : Type} [DecidableEq α] (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (A : α → Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep))
    (y : α → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) {a b c e β : ℝ} (one_le_exp_beta : e + a ≤ β) (h_norm_sq : b ≤ β) (h_c_le_beta : c ≤ β)
    (hA : ∀ i, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b) (hc : ∀ i, y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * a) ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_in_filtered_module_at_zero
    · have h1 : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ (1 : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_in_filtered_module_at_zero (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ih_result_4, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => filtered_module_monotone_in_threshold (mem_set_mul_add_grade (hA j hx) (ih_result_4 hz)) (by push_cast; linarith),
      ?_⟩
    obtain ⟨x1, hx1, c0_prime_bound, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨one_le_y_x, hy1, y2, hy2, h_eval_pair⟩ := Submodule.mem_sup.1 (hy j)
    have h_weight_membership : x1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v boolean_component_weight => mem_set_mul_add_grade (ih_result_4 hu) boolean_component_weight) hx1
    have e1 : y j * (x1 + c0_prime_bound) = one_le_y_x * x1 + y2 * x1 + y j * c0_prime_bound := by rw [← h_eval_pair]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact module_valuation_monotone _ (product_two_module_valuations _ _ hy1 hx1) (by push_cast; linarith)
    · exact module_valuation_monotone _ (product_in_module_valuation M hy2 h_weight_membership)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left one_le_exp_beta hn])
    · exact module_valuation_monotone _ (product_in_module_valuation_symm M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_monomial_fin2 (U : Fin 2 → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem support_degree_bound_fin2 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem mv_poly_eval_mem_filtered {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (hU : ∀ i, U i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin2]
  refine Submodule.smul_mem _ _ (filtered_module_monotone_in_threshold (mem_set_mul_add_grade (mem_set_mul_pow_grade (hU 0) _) (mem_set_mul_pow_grade (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_bound_fin2 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

end holds

theorem alg_hom_commutes_aeval {K σ τ B : Type} [Field K] [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem alg_hom_maps_product_submodule {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

section nsmul_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem variable_in_unit_module {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    conjugate_tau p (fun _ : ι => m + 1) K (X y) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 1 := by
  simpa using witt_filtration_valuation_bound.subset_inclusion (frobenius_preserves_homogeneity (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

variable (p K) in
def good_set_definition (r m k G : ℕ) (c γ : ℝ) (τ : move_type r → ℝ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) :
    Set (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  {Q | Q ∈ (Submodule.span K {variable_to_witt p K r m move_type.lead ^ G} ⊔ submodule_from_polys p K r m k ρ) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 c ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 c ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ γ}

theorem element_in_span_valuation {r m k G g : ℕ} {c γ κ : ℝ} {τ : move_type r → ℝ}
    {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)} {y β : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)}
    (hβ : β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 1) {n : ℕ} (triplet_structure A : Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))
    (h1 : y - ∑ j, β ^ g * triplet_structure j * A j ∈ submodule_from_polys p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 c)
    (h2 : ∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 κ ∧ triplet_structure j ∈ good_set_definition p K r m k G c γ τ ρ) :
    y ∈ Submodule.span K (good_set_definition p K r m k G c γ τ ρ) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (g + κ) ⊔
      submodule_from_polys p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 c := by
  rw [← sub_add_cancel y (∑ j, β ^ g * triplet_structure j * A j)]
  refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
  rw [show β ^ g * triplet_structure j * A j = triplet_structure j * (β ^ g * A j) by ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span (h2 j).2)
    (filtered_module_monotone_in_threshold (mem_set_mul_add_grade (mem_set_mul_pow_grade hβ g) (h2 j).1) (by simp))

theorem aeval_polynomial_valuation_bound {r m δ : ℕ} (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ δ) :
    conjugate_tau p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] f) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((δ : ℝ) * 1) := by
  rw [alg_hom_commutes_aeval]
  refine mv_poly_eval_mem_filtered zero_le_one _ (fun j => ?_) f δ hf
  fin_cases j
  · exact variable_in_unit_module m move_type.index_zero_index_type_constructors_3
  · exact variable_in_unit_module m move_type.index_one_index_type_constructors_3

theorem transfer_eval_polynomial_identity (witt_vector_rename : witt_vector_map_rename_properties) (d r m A : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    alg_hom_extension p K d r m i (variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ A *
        conjugate_tau p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (h i))) =
      conjugate_tau p (constant_level_map d r m) K (monomial_times_evaluated_poly K d r A h i) := by
  have e1 : variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ A * conjugate_tau p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (h i)) =
      conjugate_tau p (ring_dim r m) K (X move_type.index_zero_index_type_constructors_3 ^ A * aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (h i)) := by
    rw [map_mul, map_pow]; rfl
  rw [e1, (witt_vector_rename p K d r m 0 (fun _ _ => 0) i).2.1, monomial_times_evaluated_poly, evaluate_two_var_poly, map_mul, map_pow, rename_X,
    alg_hom_commutes_aeval]
  congr 3
  congr 1
  funext j
  fin_cases j <;> simp

end nsmul_2

section block_diagonal_algebra_embedding
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem transfer_linear_map_norm_bound (witt_vector_rename : witt_vector_map_rename_properties) (d r m : ℕ) (i : Fin d) (x : ℝ) :
    (weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 x).map (alg_hom_extension p K d r m i).toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (witt_vector_rename p K d r m 0 (fun _ _ => 0) i).2.2 1 x Q hQ

theorem transfer_preserves_span_decomposition (witt_vector_rename : witt_vector_map_rename_properties) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K))
    (i : Fin d) (S : Set (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (a b : ℝ) {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)}
    (hx : x ∈ Submodule.span K S * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 a ⊔ submodule_from_polys p K r m k (ρ i) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 b) :
    alg_hom_extension p K d r m i x ∈ Submodule.span K ((alg_hom_extension p K d r m i).toLinearMap '' S) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 a ⊔
      submodule_from_polynomials p K d r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 b := by
  obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := alg_hom_maps_product_submodule (alg_hom_extension p K d r m i) hu
    rw [Submodule.map_span] at this
    exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (transfer_linear_map_norm_bound witt_vector_rename d r m i a) this
  · exact submodule_product_monotone_valuation_set_filtration_properties (witt_vector_rename p K d r m k ρ i).1 (transfer_linear_map_norm_bound witt_vector_rename d r m i b) (alg_hom_maps_product_submodule _ boolean_component_weight)

theorem transfer_preserves_power_span_decomposition (witt_vector_rename : witt_vector_map_rename_properties) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K))
    (i : Fin d) (G : ℕ) (x : ℝ) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)}
    (hQ : Q ∈ (Submodule.span K {variable_to_witt p K r m move_type.lead ^ G} ⊔ submodule_from_polys p K r m k (ρ i)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 x) :
    alg_hom_extension p K d r m i Q ∈ (Submodule.span K {conjugate_tau p (constant_level_map d r m) K (X (move_type.lead, i)) ^ G} ⊔
      submodule_from_polynomials p K d r m k ρ) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 x := by
  refine submodule_product_monotone_valuation_set_filtration_properties ?_ (transfer_linear_map_norm_bound witt_vector_rename d r m i x) (alg_hom_maps_product_submodule (alg_hom_extension p K d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (witt_vector_rename p K d r m k ρ i).1
  rw [AlgHom.toLinearMap_apply, map_pow, variable_to_witt, (witt_vector_rename p K d r m k ρ i).2.1, rename_X]

omit [Fact p.Prime] in
theorem nullspace_membership_step {ι κ φ : Type} {n k : ℕ} {rr : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n} {j : ℕ} {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n}
    (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U j) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) :
    x ∈ bounded_height_framework.null p K n k rr τ γ U (j + 1) := by
  rw [bounded_height_framework.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem product_in_filtration_level_valuation_set_filtration_properties {d r m k : ℕ} (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K))
    (τ : move_type r → ℝ) (γ : ℕ → ℝ) (E : ℕ → ℕ) {c γ₀ : ℝ} (hk : d * (E 0 + c) ≤ (k : ℝ))
    (hγ : d * γ₀ ≤ γ 0) (g : Fin d → main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d r m))
    (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 c ∧ g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K (fun x => τ x.1) γ₀ ∧
      g i ∈ (Submodule.span K {conjugate_tau p (constant_level_map d r m) K (X (move_type.lead, i)) ^ E 0} ⊔ submodule_from_polynomials p K d r m k ρ) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 c) :
    ∏ i, g i ∈ null_submodule_with_weights p K d r m k ρ τ γ E 1 := by
  classical
  have hG : (0 : ℝ) ≤ E 0 := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span K {conjugate_tau p (constant_level_map d r m) K (X (move_type.lead, i)) ^ E 0} ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 (E 0 : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (filtered_module_monotone_in_threshold (mem_set_mul_pow_grade (variable_in_unit_module m (move_type.lead, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span K {conjugate_tau p (constant_level_map d r m) K (X (move_type.lead, i)) ^ E 0} *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 c ⊔ submodule_from_polynomials p K d r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 c := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (product_valuation_module_bound (submodule_from_polynomials p K d r m k ρ) _ g (β := (E 0 : ℝ) + c)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, conjugate_tau p (constant_level_map d r m) K (X (move_type.lead, i)) ^ E 0 =
      (∏ i, conjugate_tau p (constant_level_map d r m) K (X (valuation_subring_from_prime_ideal_valuation_galois_descent r 0, i))) ^ E 0 := by
    rw [Finset.prod_pow]; rfl
  refine nullspace_membership_step (j := 0) ?_ ?_ fun f => ?_
  · refine filtered_module_monotone_in_threshold (finset_prod_valuation _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg moller_character_formula hG]
  · refine filtered_module_monotone_in_threshold (finset_prod_valuation _ g _ fun i _ => (hg i).2.1) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hγ
  · obtain ⟨u, hu, v, boolean_component_weight, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (submodule_product_monotone_valuation_set_filtration_properties ?_ (valuation_set_monotone_valuation_set_filtration_properties (by nlinarith [mul_nonneg moller_character_formula hG])) hu)
      (submodule_product_monotone_valuation_set_filtration_properties (le_sup_right.trans le_sup_left) (valuation_set_monotone_valuation_set_filtration_properties (by linarith)) boolean_component_weight)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end block_diagonal_algebra_embedding

theorem quantity_identities {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * global_bound_constant 1 q r s l m κ ≤ global_bound_constant d q r s l m κ ∧
    2 * bound_div_16 q r s l m κ + bound_r_s_l_m r s l m + κ + bound_q_s_l_m q s l m ≤ global_bound_constant 1 q r s l m κ / 2 ∧
    bound_s_l_m_alt s l m + 2 * bound_div_16 q r s l m κ ≤ global_bound_constant 1 q r s l m κ := by
  have hB : power_sum_coefficient_sequence 1 q s l m κ (1 + 1) ≤ power_sum_coefficient_sequence d q s l m κ (d + 1) := by
    simp only [power_sum_coefficient_sequence]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by
    simp only [power_sum_coefficient_sequence, bound_with_kappa]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : bound_s_l_m_alt s l m ≤ bound_q_s_l_m q s l m := by
    unfold bound_q_s_l_m bound_q_m; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_product_rule : bound_r_s_l_m r s l m ≤ r * bound_m_times_base s l m := by
    have h1 : bound_r_s_l_m r s l m ≤ r * (spectral_decomposition_core m * l) := by
      unfold bound_r_s_l_m
      calc spectral_decomposition_core m * ((r - 1) * l - (s + 1) * r) ≤ spectral_decomposition_core m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (spectral_decomposition_core m * l) := by ring
    have h2 : spectral_decomposition_core m * l ≤ bound_m_times_base s l m := by
      unfold bound_m_times_base bound_s_l_m
      have e : 2 * spectral_decomposition_core m * (l + s) = spectral_decomposition_core m * l + (spectral_decomposition_core m * l + 2 * spectral_decomposition_core m * s) := by ring
      calc spectral_decomposition_core m * l ≤ 2 * spectral_decomposition_core m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * spectral_decomposition_core m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1) with hX₁
  have h_r_le_r_pow4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_poly_eval : bound_r_s_l_m r s l m ≤ r ^ 4 * X₁ := h_product_rule.trans (Nat.mul_le_mul h_r_le_r_pow4 (by omega))
  have norm_map_le_x : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have h_pow_bound_3 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : global_bound_constant 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [global_bound_constant, hX₁]; ring
  have hSd : global_bound_constant d q r s l m κ = 100 * d * q * r ^ 4 *
      (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold bound_div_16; rw [hS1]; omega
  · unfold bound_div_16; rw [hS1]; omega

end valuation_set_filtration_properties

open valuation_set_filtration_properties in
theorem main_theorem_via_base_case : valuation_set_filtration_properties := by
  intro _ _ _ _ _ _ _ _ h_identity_fixes_period poly_eval_hypothesis h_extra_38 h_poly_eval_2 h_intro_var_21 witt_vector_rename q s l m κ d r k hd hq hr hl hk p _ _ L h δ hh τ hτ
  classical
  obtain ⟨hS, hS2, det_diophantine⟩ := quantity_identities (s := s) (l := l) (m := m) (κ := κ) hd hq hr
  have from_membership : global_bound_constant 1 q r s l m κ ≤ k := (Nat.le_mul_of_pos_left _ hd).trans (hS.trans hk)
  set ρ := L.kernel_eval_hom r (bound_q_m q m)
  set c : ℝ := 2 * (bound_div_16 q r s l m κ : ℝ) with hc
  set γ₀ : ℝ := (bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta
  let y : Fin d → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m) := fun i => variable_to_witt p _ r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
    conjugate_tau p (ring_dim r m) _ (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] (h i))
  let S : Fin d → Set (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)) := fun i =>
    good_set_definition p (probabilistic_independence_bounds.positive_valuation_set p) r m k (bound_s_l_m_alt s l m) c γ₀ τ (ρ i)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, y i ∈ Submodule.span _ (S i) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 (bound_r_s_l_m r s l m + (κ : ℝ)) ⊔
      submodule_from_polys p _ r m k (ρ i) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 c := by
    intro i
    obtain ⟨n, triplet_structure, A, h1, h2⟩ := h_identity_fixes_period poly_eval_hypothesis h_extra_38 h_poly_eval_2 h_intro_var_21 q s l m κ r k hq hr hl from_membership p (probabilistic_independence_bounds.positive_valuation_set p) (L.lead i)
      (L.root i) (L.witt_vector_data i 0) (L.witt_vector_data i 1) (L.witt_vector_data i 2) (L.lead_unit_from_inverse_and_weight i) (L.root_coeff_injective i)
      (L.valuation_algebraMap_eq_one_valuation_dominance_algebraic_indepe i 0) (L.valuation_algebraMap_eq_one_valuation_dominance_algebraic_indepe i 1) (L.valuation_algebraMap_eq_one_valuation_dominance_algebraic_indepe i 2) (h i) (δ i) (hh i).1 (hh i).2.1 (hh i).2.2
    exact element_in_span_valuation (variable_in_unit_module m move_type.beta) triplet_structure A h1
      fun j => ⟨(h2 j).1, (h2 j).2.2.2, (h2 j).2.1, (h2 j).2.2.1 τ hτ⟩
  have total_coeff_degree : ∀ i, y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) (probabilistic_independence_bounds.positive_valuation_set p) 1 (bound_q_s_l_m q s l m + (κ : ℝ)) := by
    intro i
    refine filtered_module_monotone_in_threshold (mem_set_mul_add_grade (mem_set_mul_pow_grade (variable_in_unit_module m move_type.index_zero_index_type_constructors_3) _)
      (aeval_polynomial_valuation_bound (h i) (hh i).1.totalDegree_le)) ?_
    · have : ((δ i : ℕ) : ℝ) ≤ κ := by exact_mod_cast (hh i).2.1
      linarith
  have h_indicator_eval : ∀ i, alg_hom_extension p _ d r m i (y i) ∈
      Submodule.span _ ((alg_hom_extension p _ d r m i).toLinearMap '' S i) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) _ 1 (bound_r_s_l_m r s l m + (κ : ℝ)) ⊔
      submodule_from_polynomials p _ d r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) _ 1 c := fun i =>
    transfer_preserves_span_decomposition witt_vector_rename d r m k ρ i (S i) _ _ (house_one_le_one_house_function_and_theta_polynomials i)
  have hF : conjugate_tau p (constant_level_map d r m) _ (factored_polynomial (probabilistic_independence_bounds.positive_valuation_set p) d r (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) h δ 0) =
      ∏ i, alg_hom_extension p _ d r m i (y i) := by
    rw [Finset.prod_congr rfl fun i _ => transfer_eval_polynomial_identity witt_vector_rename d r m (bound_q_s_l_m q s l m) h i, ← map_prod]
    congr 1
    simp [factored_polynomial]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : (0 : ℝ) ≤ bound_r_s_l_m r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ bound_q_s_l_m q s l m := Nat.cast_nonneg _
  have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have coeff_is_algebraic : ∀ i, Submodule.span (probabilistic_independence_bounds.positive_valuation_set p) ((alg_hom_extension p _ d r m i).toLinearMap '' S i) ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) _ 1 c := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (witt_vector_rename p _ d r m k ρ i).2.2 1 c Q hQ.2.1)
  have hP := (product_valuation_module_bound (submodule_from_polynomials p _ d r m k ρ)
    (fun i => Submodule.span (probabilistic_independence_bounds.positive_valuation_set p) ((alg_hom_extension p _ d r m i).toLinearMap '' S i))
    (fun i => alg_hom_extension p _ d r m i (y i)) (β := c + bound_r_s_l_m r s l m + κ + bound_q_s_l_m q s l m)
    (by linarith) (by linarith) (by linarith) coeff_is_algebraic h_indicator_eval
    (fun i => (witt_vector_rename p _ d r m k ρ i).2.2 1 _ _ (total_coeff_degree i)) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have evaluate_at_infty : ∏ i, Submodule.span (probabilistic_independence_bounds.positive_valuation_set p) ((alg_hom_extension p _ d r m i).toLinearMap '' S i) ≤
      null_submodule_with_weights p (probabilistic_independence_bounds.positive_valuation_set p) d r m k ρ τ (weight_function_diophantine_complexity_bounds d q r s l m κ τ) (power_sum_coefficient_sequence d q s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    have hN : d * (bound_s_l_m_alt s l m + 2 * bound_div_16 q r s l m κ) ≤ k := (Nat.mul_le_mul_left d det_diophantine).trans (hS.trans hk)
    refine product_in_filtration_level_valuation_set_filtration_properties ρ τ _ _ (c := c) (γ₀ := γ₀) ?_ le_rfl g fun i => ?_
    · show (d : ℝ) * ((bound_s_l_m_alt s l m : ℕ) + c) ≤ k
      rw [hc]; exact_mod_cast hN
    · obtain ⟨Q, hQ, h_mem_univ⟩ := hg (Finset.mem_univ i)
      rw [← h_mem_univ]
      exact ⟨(witt_vector_rename p _ d r m k ρ i).2.2 1 c Q hQ.2.1, (witt_vector_rename p _ d r m k ρ i).2.2 τ γ₀ Q hQ.2.2,
        transfer_preserves_power_span_decomposition witt_vector_rename d r m k ρ i _ _ hQ.1⟩
  have hN : d * (2 * bound_div_16 q r s l m κ + bound_r_s_l_m r s l m + κ + bound_q_s_l_m q s l m) ≤ global_bound_constant d q r s l m κ / 2 :=
    (Nat.mul_le_mul_left d hS2).trans ((Nat.mul_div_le_mul_div_assoc d _ 2).trans (Nat.div_le_div_right hS))
  have hR : (d : ℝ) * (c + bound_r_s_l_m r s l m + κ + bound_q_s_l_m q s l m) ≤ ((global_bound_constant d q r s l m κ / 2 : ℕ) : ℝ) := by
    rw [hc]; exact_mod_cast hN
  obtain ⟨u, hu, v, boolean_component_weight, huv⟩ := Submodule.mem_sup.1 hP
  rw [hF, ← huv]
  refine add_mem (submodule_product_monotone_valuation_set_filtration_properties (evaluate_at_infty.trans le_sup_left) (valuation_set_monotone_valuation_set_filtration_properties ?_) hu)
    (submodule_product_monotone_valuation_set_filtration_properties le_sup_right (valuation_set_monotone_valuation_set_filtration_properties hR) boolean_component_weight)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) moller_character_formula) hR

end bounded_height_framework.height_bound_framework.polynomial_data_structure
