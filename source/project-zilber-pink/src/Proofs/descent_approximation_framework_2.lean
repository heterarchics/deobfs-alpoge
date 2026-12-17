import Mathlib
import Proofs.descent_approximation
import Proofs.descent_approximation_framework

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains

abbrev restrict_domain_descent_approximation_framework (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) : data_bundle_almost_complex_lattice_automorphic := ⟨D.n, D.L, y, connectedComponentIn_subset _ _ hy⟩

theorem restrict_domain_preserves_set (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) : (restrict_domain_descent_approximation_framework D y hy).X = D.X := by
  show connectedComponentIn (special_mu_set D.L) y = connectedComponentIn (special_mu_set D.L) D.y₀
  exact (connectedComponentIn_eq hy).symm

theorem analytic_on_product (D : data_bundle_almost_complex_lattice_automorphic) (f g : vec_2 D.n ℝ → ℂ) (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) :
    D.smooth_decay_condition (fun x => f x * g x) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, h_measurable_rep⟩ := hg
  exact ⟨fun z => φ z * ψ z, hφ.mul hψ, fun y hy => by simp only [hfφ y hy, h_measurable_rep y hy]⟩

theorem analytic_on_power (D : data_bundle_almost_complex_lattice_automorphic) (f : vec_2 D.n ℝ → ℂ) (hf : D.smooth_decay_condition f) (k : ℕ) : D.smooth_decay_condition (fun x => f x ^ k) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  exact ⟨fun z => φ z ^ k, hφ.pow k, fun y hy => by simp only [hfφ y hy]⟩

theorem cast_mul_matrix {n : ℕ} (A B : sq_matrix n ℚ) : over_morphism_component_properties (A * B) = over_morphism_component_properties A * over_morphism_component_properties B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa [over_morphism_component_properties] using h

theorem map_cast_mul_matrix {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin c) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa using h

theorem map_cast_mul_vec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (x : vec_2 b ℚ) :
    int_to_rat_coe (A *ᵥ x) = A.map (Rat.cast : ℚ → ℝ) *ᵥ int_to_rat_coe x := by
  ext i
  simp [int_to_rat_coe, Matrix.mulVec, dotProduct]

theorem central_element_commutes_descent_approximation_framework (D : data_bundle_almost_complex_lattice_automorphic) (ω : sq_matrix D.n ℚ) (hω : ω ∈ commutant_of_lie_element D) (x : vec_2 D.n ℝ) :
    over_morphism_component_properties ω * ad D.L ℝ x = ad D.L ℝ x * over_morphism_component_properties ω := by
  have key : ∀ i, over_morphism_component_properties ω * (D.L.c i).map (Int.cast : ℤ → ℝ) = (D.L.c i).map (Int.cast : ℤ → ℝ) * over_morphism_component_properties ω := by
    intro i
    have h := hω (Pi.single i 1)
    have hs : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
      simp [ad, Pi.single_apply]
    rw [hs] at h
    have h2 := congrArg (fun M : sq_matrix D.n ℚ => M.map (Rat.cast : ℚ → ℝ)) h
    simp only [map_cast_mul_matrix, Matrix.map_map] at h2
    have hc : ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → ℝ) := by
      funext z; simp
    rw [hc] at h2
    exact h2
  simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, key]

theorem span_element_commutes_adjoint (D : data_bundle_almost_complex_lattice_automorphic) (P : sq_matrix D.n ℝ) (hP : P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D)) (x : vec_2 D.n ℝ) :
    P * ad D.L ℝ x = ad D.L ℝ x * P := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact central_element_commutes_descent_approximation_framework D ω hω x
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem span_commutes_with_commuting_T (D : data_bundle_almost_complex_lattice_automorphic) (T : sq_matrix D.n ℝ) (hT : ∀ ω ∈ commutant_of_lie_element D, over_morphism_component_properties ω * T = T * over_morphism_component_properties ω) (Q : sq_matrix D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D)) : Q * T = T * Q := by
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hT ω hω
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem intertwiner_preserves_span (D D' : data_bundle_almost_complex_lattice_automorphic) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (hg : ∀ ω ∈ commutant_of_lie_element D', ∃ ω' ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), g * over_morphism_component_properties ω = ω' * g) (P : sq_matrix D'.n ℝ)
    (hP : P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D')) : ∃ Q ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), g * P = Q * g := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hg ω hω
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h_degree_bound_35, hQa, idempotent_commutes_with_a⟩ := ha
    obtain ⟨algebraic_closure_Q_in_C, hQb, prime_bound⟩ := hb
    exact ⟨h_degree_bound_35 + algebraic_closure_Q_in_C, Submodule.add_mem _ hQa hQb, by rw [Matrix.mul_add, idempotent_commutes_with_a, prime_bound, Matrix.add_mul]⟩
  | smul r a _ ha =>
    obtain ⟨h_degree_bound_35, hQa, idempotent_commutes_with_a⟩ := ha
    exact ⟨r • h_degree_bound_35, Submodule.smul_mem _ r hQa, by rw [Matrix.mul_smul, idempotent_commutes_with_a, Matrix.smul_mul]⟩

theorem right_cancellation_full_rank_matrix {m p q : ℕ} (g : Matrix (Fin m) (Fin p) ℝ) (hg : g.rank = m) (A B : Matrix (Fin q) (Fin m) ℝ)
    (h : A * g = B * g) : A = B := by
  have htop : LinearMap.range g.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hg
  have boolean_component_weight : ∀ y, A *ᵥ y = B *ᵥ y := by
    intro y
    have hy : y ∈ LinearMap.range g.mulVecLin := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  ext i k
  have := congrFun (boolean_component_weight (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem exists_rational_basis_decomposition {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : ∃ B, denominators_bounded_by B α := by
  refine ⟨∏ i, ∏ j, (α i j).den, ∏ i, ∏ j, (α i j).den, ?_, le_refl _, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
  · intro i j
    exact (Finset.dvd_prod_of_mem (fun j => (α i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (α i j).den) (Finset.mem_univ i))

theorem intertwiner_commutation_real_lift (D₀ D D' : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ)
    (t₀ : sq_matrix D₀.n ℚ) (t : sq_matrix D.n ℚ) (t' : sq_matrix D'.n ℚ) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (ht : t * ι = ι * t₀) (htc : ∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω)
    (ht' : t' * ι' = ι' * t₀) (t_in_ideal : ∀ ω ∈ commutant_of_lie_element D', ω * t' = t' * ω)
    (gcd_minus_one : g * ι'.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ))
    (hg : ∀ ω ∈ commutant_of_lie_element D', ∃ ω' ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), g * over_morphism_component_properties ω = ω' * g)
    (exists_integer_valued_element_sharing_kernel : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : sq_matrix D'.n ℚ) (x : vec_2 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x}) : g * over_morphism_component_properties t' = over_morphism_component_properties t * g := by
  have h_continuous_4 : ∀ Q ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), Q * over_morphism_component_properties t = over_morphism_component_properties t * Q := by
    intro Q hQ
    exact span_commutes_with_commuting_T D (over_morphism_component_properties t) (fun ω hω => by rw [← cast_mul_matrix, ← cast_mul_matrix, htc ω hω]) Q hQ
  have hι : over_morphism_component_properties t * ι.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ) * over_morphism_component_properties t₀ := by
    simp only [over_morphism_component_properties]; rw [← map_cast_mul_matrix, ← map_cast_mul_matrix, ht]
  have hι' : over_morphism_component_properties t' * ι'.map (Rat.cast : ℚ → ℝ) = ι'.map (Rat.cast : ℚ → ℝ) * over_morphism_component_properties t₀ := by
    simp only [over_morphism_component_properties]; rw [← map_cast_mul_matrix, ← map_cast_mul_matrix, ht']
  have hgen : ∀ v : vec_2 D'.n ℚ, g *ᵥ (over_morphism_component_properties t' *ᵥ int_to_rat_coe v) = over_morphism_component_properties t *ᵥ (g *ᵥ int_to_rat_coe v) := by
    intro v
    have boolean_component_weight : v ∈ Submodule.span ℚ {v | ∃ (ω : sq_matrix D'.n ℚ) (x : vec_2 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x} := exists_integer_valued_element_sharing_kernel Submodule.mem_top
    induction boolean_component_weight using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, x, hω, rfl⟩ := hy
      obtain ⟨ω', h_omega_ge_half, e⟩ := hg ω hω
      have h1 : int_to_rat_coe (ω *ᵥ ι' *ᵥ x) = over_morphism_component_properties ω *ᵥ (ι'.map (Rat.cast : ℚ → ℝ) *ᵥ int_to_rat_coe x) := by
        rw [map_cast_mul_vec, map_cast_mul_vec] <;> rfl
      have hc : over_morphism_component_properties t' * over_morphism_component_properties ω = over_morphism_component_properties ω * over_morphism_component_properties t' := by rw [← cast_mul_matrix, ← cast_mul_matrix, t_in_ideal ω hω]
      have key : g * (over_morphism_component_properties t' * (over_morphism_component_properties ω * ι'.map (Rat.cast : ℚ → ℝ))) =
          over_morphism_component_properties t * (g * (over_morphism_component_properties ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
        calc g * (over_morphism_component_properties t' * (over_morphism_component_properties ω * ι'.map (Rat.cast : ℚ → ℝ)))
            = g * (over_morphism_component_properties ω * (over_morphism_component_properties t' * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← Matrix.mul_assoc (over_morphism_component_properties t'), hc, Matrix.mul_assoc]
          _ = ω' * (g * ι'.map (Rat.cast : ℚ → ℝ) * over_morphism_component_properties t₀) := by
              rw [hι', ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ω' * (over_morphism_component_properties t * ι.map (Rat.cast : ℚ → ℝ)) := by rw [gcd_minus_one, ← hι]
          _ = over_morphism_component_properties t * (ω' * ι.map (Rat.cast : ℚ → ℝ)) := by
              rw [← Matrix.mul_assoc, h_continuous_4 ω' h_omega_ge_half, Matrix.mul_assoc]
          _ = over_morphism_component_properties t * (g * (over_morphism_component_properties ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← gcd_minus_one, ← Matrix.mul_assoc ω', ← e, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mulVec_mulVec]
      rw [key]
    | zero =>
      have cq_ne_zero : int_to_rat_coe (0 : vec_2 D'.n ℚ) = 0 := by ext i; simp [int_to_rat_coe]
      simp [cq_ne_zero]
    | add a b _ _ ha hb =>
      have cq_ne_zero : int_to_rat_coe (a + b) = int_to_rat_coe a + int_to_rat_coe b := by ext i; simp [int_to_rat_coe]
      simp only [cq_ne_zero, Matrix.mulVec_add, ha, hb]
    | smul r a _ ha =>
      have cq_ne_zero : int_to_rat_coe (r • a) = (r : ℝ) • int_to_rat_coe a := by ext i; simp [int_to_rat_coe]
      simp only [cq_ne_zero, Matrix.mulVec_smul, ha]
  ext a b
  have h := congrFun (hgen (Pi.single b 1)) a
  have hs : int_to_rat_coe (Pi.single b (1 : ℚ)) = Pi.single b (1 : ℝ) := by
    ext i; by_cases h : i = b <;> simp [int_to_rat_coe, Pi.single_apply, h]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using h


theorem unit_determinant_commutation_span (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) (hα : D.matroid_isomorphism D α) (differentiability_of_matrix_determinant : IsUnit α.det) (Q : sq_matrix D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D)) : ∃ Q' ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), Q' * over_morphism_component_properties α = over_morphism_component_properties α * Q := by
  have hinv : α * α⁻¹ = 1 := Matrix.mul_nonsing_inv α differentiability_of_matrix_determinant
  have hinv' : α⁻¹ * α = 1 := Matrix.nonsing_inv_mul α differentiability_of_matrix_determinant
  have h_ad_action : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hα.2.2.1
  have h1 : ∀ z, α * ad D.L ℚ (α⁻¹ *ᵥ z) = ad D.L ℚ z * α := by
    intro z
    have := h_ad_action (α⁻¹ *ᵥ z)
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
  have hk : ∀ z, α⁻¹ * ad D.L ℚ z = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by
    intro z
    calc α⁻¹ * ad D.L ℚ z = α⁻¹ * ad D.L ℚ z * (α * α⁻¹) := by rw [hinv, mul_one]
      _ = α⁻¹ * (ad D.L ℚ z * α) * α⁻¹ := by simp only [mul_assoc]
      _ = α⁻¹ * (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * α⁻¹ := by rw [h1]
      _ = (α⁻¹ * α) * ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by simp only [mul_assoc]
      _ = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by rw [hinv', one_mul]
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨over_morphism_component_properties (α * q * α⁻¹), ⟨α * q * α⁻¹, ?_, rfl⟩ |> Submodule.subset_span, ?_⟩
    · intro z
      calc α * q * α⁻¹ * ad D.L ℚ z = α * (q * (α⁻¹ * ad D.L ℚ z)) := by simp only [mul_assoc]
        _ = α * (q * (ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹)) := by rw [hk z]
        _ = α * (ad D.L ℚ (α⁻¹ *ᵥ z) * q * α⁻¹) := by rw [← mul_assoc q, hq]
        _ = (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * (q * α⁻¹) := by simp only [mul_assoc]
        _ = (ad D.L ℚ z * α) * (q * α⁻¹) := by rw [h1]
        _ = ad D.L ℚ z * (α * q * α⁻¹) := by simp only [mul_assoc]
    · rw [← cast_mul_matrix, ← cast_mul_matrix]
      congr 1
      simp only [mul_assoc, hinv', mul_one]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h_degree_bound_35, hQa, idempotent_commutes_with_a⟩ := ha
    obtain ⟨algebraic_closure_Q_in_C, hQb, prime_bound⟩ := hb
    exact ⟨h_degree_bound_35 + algebraic_closure_Q_in_C, Submodule.add_mem _ hQa hQb, by rw [add_mul, mul_add, idempotent_commutes_with_a, prime_bound]⟩
  | smul r a _ ha =>
    obtain ⟨h_degree_bound_35, hQa, idempotent_commutes_with_a⟩ := ha
    exact ⟨r • h_degree_bound_35, Submodule.smul_mem _ r hQa, by rw [smul_mul_assoc, mul_smul_comm, idempotent_commutes_with_a]⟩

theorem unit_det_lift_preserves_invertibility (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) (hu : IsUnit (over_morphism_component_properties α).det) : IsUnit α.det := by
  have h : (over_morphism_component_properties α).det = ((α.det : ℚ) : ℝ) := by
    have h := RingHom.map_det (Rat.castHom ℝ) α
    simpa [over_morphism_component_properties, RingHom.mapMatrix_apply] using h.symm
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h, h0, Rat.cast_zero] at hu
  exact not_isUnit_zero hu

theorem height_bound_monotone_descent_approximation_framework (D : data_bundle_almost_complex_lattice_automorphic) (Z Z' : ℕ) (y : vec_2 D.n ℝ) (h : section_data D Z y) (one_point_weighted_sum_probabilistic_independence_bounds : Z ≤ Z') : section_data D Z' y := by
  refine ⟨h.1, fun a ha => ?_⟩
  have h1 := h.2 a ha
  have hq : 0 ≤ int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) := by
    by_contra hneg
    push_neg at hneg
    have : (Z : ℝ) * (int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
    linarith
  calc (1 : ℝ) ≤ Z * (int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a)) := h1
    _ ≤ Z' * (int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast one_point_weighted_sum_probabilistic_independence_bounds) hq

def bounded_growth_condition_descent_approximation_framework (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (X : ℕ) (t : Fin 2 → sq_matrix D.n ℚ) (i : Fin 2) : Prop :=
  ∀ B (Z k : ℕ) (f : vec_2 D.n ℝ → ℂ), 0 < k → D.smooth_decay_condition f → ∀ l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ x ∈ symplectic_structure D (over_morphism_component_properties l),
    (∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k f y ≤ 1) → section_data D Z x →
      ∃ y ∈ symplectic_structure D (over_morphism_component_properties l), section_data D ((X + 2) ^ c) y ∧ p_adic_norm_formula D k f x ≤ (X + Z + 2) ^ (c * k) * p_adic_norm_formula D k f y

theorem bounded_growth_monotone_in_exponent (c c' : ℕ) (hc : c ≤ c') (D : data_bundle_almost_complex_lattice_automorphic) (X : ℕ) (t : Fin 2 → sq_matrix D.n ℚ) (i : Fin 2)
    (h : bounded_growth_condition_descent_approximation_framework c D X t i) : bounded_growth_condition_descent_approximation_framework c' D X t i := by
  intro B Z k f hk hf l hl x hx homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_log_height_bound_2
  obtain ⟨y, hy, h_y_property, opaque_X_property_from_group_data⟩ := h B Z k f hk hf l hl x hx homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_log_height_bound_2
  refine ⟨y, hy, height_bound_monotone_descent_approximation_framework D _ _ y h_y_property (Nat.pow_le_pow_right (by omega) hc), opaque_X_property_from_group_data.trans ?_⟩
  have h0 : 0 ≤ p_adic_norm_formula D k f y := by unfold p_adic_norm_formula; positivity
  apply mul_le_mul_of_nonneg_right _ h0
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right k hc)

theorem existence_bounded_growth_under_hypotheses (hTR : lie_algebra_padic_definitions) (k_div_r_nonneg : domain_regular_axiom) (hFI : isomorphism_existence) (h_nonneg_product_13 : number_field_height_bounds_2)
    (D₀ : data_bundle_almost_complex_lattice_automorphic) (t₀ : Fin 2 → sq_matrix D₀.n ℚ) (h_regulator_bound : irreducibility_and_nonzero D₀)
    (D' : data_bundle_almost_complex_lattice_automorphic) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → sq_matrix D'.n ℚ) (hS' : irreducibility_and_nonzero D')
    (hbc' : theta_functoriality D₀ D' ι' X' X') (hex' : root_system_parameters D' ι' t₀ t') (i : Fin 2) (y' : vec_2 D'.n ℝ) (hy' : y' ∈ D'.X)
    (hRA : uniformly_expressible_family D' (over_morphism_component_properties (t' i))) (h_norm_sq_nonneg : t' i * t' i = 1) (h_bound_97 : integrality_conditions_main (t' i) y' = y')
    (P : sq_matrix D'.n ℝ) (hPs : P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D')) (hP0 : P ≠ 0) (h_closed_ball_prop : P * P = P)
    (hW : ∀ W : Submodule ℝ (vec_2 D'.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D'.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D'.pp y', integrality_conditions_main (t' i) v = v → ad D'.L ℝ v *ᵥ x ∈ W) → W = ⊥) :
    ∃ c, ∀ D ι X t, irreducibility_and_nonzero D → D'.n = D.n → theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → bounded_growth_condition_descent_approximation_framework c D X t i := by
  have hX₁ : (restrict_domain_descent_approximation_framework D' y' hy').X = D'.X := restrict_domain_preserves_set D' y' hy'
  have h_uniformly_expressible : uniformly_expressible_family (restrict_domain_descent_approximation_framework D' y' hy') (over_morphism_component_properties (t' i)) := ⟨hRA.1, by rw [hX₁]; exact hRA.2⟩
  have kernel_iff_sq_one : over_morphism_component_properties (t' i) * over_morphism_component_properties (t' i) = 1 := by
    rw [← cast_mul_matrix, h_norm_sq_nonneg]
    ext a b
    by_cases h : a = b <;> simp [over_morphism_component_properties, Matrix.one_apply, h]
  obtain ⟨c, hc⟩ := h_nonneg_product_13 (restrict_domain_descent_approximation_framework D' y' hy') (over_morphism_component_properties (t' i)) P h_uniformly_expressible kernel_iff_sq_one h_bound_97 hW hP0 h_closed_ball_prop
    (fun x => span_element_commutes_adjoint D' P hPs x)
  refine ⟨c, fun D ι X t hS hdim hbc hex => ?_⟩
  intro B Z k f hk hf l hl x hx homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_log_height_bound_2
  obtain ⟨g, h_fi_component, gcd_minus_one, h_last_component_27⟩ := hFI D₀ D' ι' D ι X' X' X X h_regulator_bound hS' hS hbc' hbc hdim
  obtain ⟨h_trace, -⟩ := hTR D' D g h_fi_component
  obtain ⟨hgr, hgn, h_growth, -⟩ := h_fi_component
  obtain ⟨α, ⟨h_alpha_eq_pr, h_alpha_property, -⟩, h_log_height_bound_4⟩ := hl
  have uniformly_expressible : uniformly_expressible_family D (over_morphism_component_properties α) := connectedComponentIn_subset {g : sq_matrix D.n ℝ | uniformly_expressible_family D g} 1 h_alpha_property
  have mixed_eq_u : IsUnit (over_morphism_component_properties α) := (Matrix.isUnit_iff_isUnit_det _).2 uniformly_expressible.1.1
  have hconj : g * over_morphism_component_properties (t' i) = over_morphism_component_properties (t i) * g :=
    intertwiner_commutation_real_lift D₀ D D' ι ι' (t₀ i) (t i) (t' i) g (hex i).1 (hex i).2 (hex' i).1 (hex' i).2 gcd_minus_one h_last_component_27
      hbc'.2.2.2.2.2
  have kernel_iff_mul_eq : over_morphism_component_properties l * over_morphism_component_properties α = over_morphism_component_properties α * over_morphism_component_properties (t i) := by rw [← cast_mul_matrix, ← cast_mul_matrix, h_log_height_bound_4]
  have h_extra_37 : (over_morphism_component_properties α * g) * over_morphism_component_properties (t' i) = over_morphism_component_properties l * (over_morphism_component_properties α * g) := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, ← kernel_iff_mul_eq, Matrix.mul_assoc]
  have hRI' : isomorphism_intertwining (restrict_domain_descent_approximation_framework D' y' hy') D (over_morphism_component_properties α * g) := by
    refine ⟨?_, hgn, ?_, ?_⟩
    · rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ uniformly_expressible.1.1]
      exact hgr
    · intro z
      show over_morphism_component_properties α * g * ad D'.L ℝ z = ad D.L ℝ ((over_morphism_component_properties α * g) *ᵥ z) * (over_morphism_component_properties α * g)
      rw [Matrix.mul_assoc, h_growth z, ← Matrix.mul_assoc, uniformly_expressible.1.2, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · show (over_morphism_component_properties α * g) *ᵥ y' ∈ D.X
      rw [← Matrix.mulVec_mulVec]
      exact uniformly_expressible.2 _ (h_trace.1 hy')
  obtain ⟨hbij, -, -, minimal_bound_result, j, hjm, restrict_domain_descent, h_partition_prop, -⟩ := hTR (restrict_domain_descent_approximation_framework D' y' hy') D (over_morphism_component_properties α * g) hRI'
  have gram_det_result : ∀ z ∈ (restrict_domain_descent_approximation_framework D' y' hy').X, inner_product_of_Z_up (restrict_domain_descent_approximation_framework D' y' hy') z ≠ 0 := by
    intro z hz
    have h := ((k_div_r_nonneg (restrict_domain_descent_approximation_framework D' y' hy') z hz).2.2.1 z hz).2.1
    exact norm_ne_zero_iff.2 h
  set f₁ : vec_2 D'.n ℝ → ℂ := fun z => f ((over_morphism_component_properties α * g) *ᵥ z) * (j z)⁻¹ ^ k with hf₁
  have h_red : ∀ z ∈ (restrict_domain_descent_approximation_framework D' y' hy').X, p_adic_norm_formula (restrict_domain_descent_approximation_framework D' y' hy') k f₁ z = p_adic_norm_formula D k f ((over_morphism_component_properties α * g) *ᵥ z) := by
    intro z hz
    have eval2_eq_upper_half := (h_partition_prop z hz).1
    have hj0 : j z ≠ 0 := by
      intro h0
      apply gram_det_result z hz
      rw [← eval2_eq_upper_half, h0]
      simp
    have ha : 0 < ‖j z‖ := norm_pos_iff.2 hj0
    have hG : 0 ≤ inner_product_of_Z_up D ((over_morphism_component_properties α * g) *ᵥ z) := norm_nonneg _
    simp only [p_adic_norm_formula, hf₁]
    rw [← eval2_eq_upper_half, show (‖j z‖ ^ 2 * inner_product_of_Z_up D ((over_morphism_component_properties α * g) *ᵥ z)) ^ k = (‖j z‖ ^ k) ^ 2 * inner_product_of_Z_up D ((over_morphism_component_properties α * g) *ᵥ z) ^ k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_mul, norm_pow, norm_inv, inv_pow]
    field_simp
  have h_diff_at_zero_4 : (restrict_domain_descent_approximation_framework D' y' hy').smooth_decay_condition f₁ :=
    analytic_on_product _ _ _ ((minimal_bound_result f).1 hf) (analytic_on_power _ _ restrict_domain_descent.1 k)
  have is_unit_preserved_under_ring_map : ∀ z ∈ symplectic_structure (restrict_domain_descent_approximation_framework D' y' hy') (over_morphism_component_properties (t' i)), (over_morphism_component_properties α * g) *ᵥ z ∈ symplectic_structure D (over_morphism_component_properties l) := by
    intro z hz
    refine ⟨hbij.1 hz.1, ?_⟩
    rw [Matrix.mulVec_mulVec, ← h_extra_37, ← Matrix.mulVec_mulVec, hz.2]
  have h_boundary_ne_top : ∀ z ∈ symplectic_structure (restrict_domain_descent_approximation_framework D' y' hy') (over_morphism_component_properties (t' i)), p_adic_norm_formula (restrict_domain_descent_approximation_framework D' y' hy') k f₁ z ≤ 1 := by
    intro z hz
    rw [h_red z hz.1]
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (is_unit_preserved_under_ring_map z hz)
  have center_eq_comap : ∀ ω : sq_matrix D.n ℝ, ω * (over_morphism_component_properties α * g) = (over_morphism_component_properties α * g) * P → ω ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D) := by
    intro ω hω
    obtain ⟨Q, hQ, integer_primitive⟩ := intertwiner_preserves_span D D' g h_last_component_27 P hPs
    obtain ⟨Q', hQ', h_sum_coefficients⟩ := unit_determinant_commutation_span D α h_alpha_eq_pr (unit_det_lift_preserves_invertibility D α uniformly_expressible.1.1) Q hQ
    have e1 : (ω * over_morphism_component_properties α) * g = (Q' * over_morphism_component_properties α) * g := by
      calc (ω * over_morphism_component_properties α) * g = ω * (over_morphism_component_properties α * g) := Matrix.mul_assoc _ _ _
        _ = over_morphism_component_properties α * g * P := hω
        _ = over_morphism_component_properties α * (g * P) := Matrix.mul_assoc _ _ _
        _ = over_morphism_component_properties α * (Q * g) := by rw [integer_primitive]
        _ = (over_morphism_component_properties α * Q) * g := (Matrix.mul_assoc _ _ _).symm
        _ = (Q' * over_morphism_component_properties α) * g := by rw [h_sum_coefficients]
    have e2 := right_cancellation_full_rank_matrix g (hgr.trans hgn) _ _ e1
    have h_witness_1 : (over_morphism_component_properties α).rank = D.n := by
      rw [Matrix.rank_of_isUnit _ mixed_eq_u, Fintype.card_fin]
    have g_inverse_lipschitz := right_cancellation_full_rank_matrix (over_morphism_component_properties α) h_witness_1 _ _ e2
    rw [g_inverse_lipschitz]
    exact hQ'
  obtain ⟨x₁, hx₁, hgx⟩ := hbij.2.2 hx.1
  have hgx' : (over_morphism_component_properties α * g) *ᵥ x₁ = x := hgx
  have h_x1_in_symplectic : x₁ ∈ symplectic_structure (restrict_domain_descent_approximation_framework D' y' hy') (over_morphism_component_properties (t' i)) := by
    refine ⟨hx₁, ?_⟩
    apply hbij.2.1 (h_uniformly_expressible.2 x₁ hx₁) hx₁
    show (over_morphism_component_properties α * g) *ᵥ (over_morphism_component_properties (t' i) *ᵥ x₁) = (over_morphism_component_properties α * g) *ᵥ x₁
    rw [Matrix.mulVec_mulVec, h_extra_37, ← Matrix.mulVec_mulVec, hgx', hx.2]
  obtain ⟨y₁, hy₁, h_y_property, opaque_X_property_from_group_data⟩ := hc D (over_morphism_component_properties α * g) X Z k f₁ hS hRI' center_eq_comap hbc.2.2.2.2.1 hk h_diff_at_zero_4 h_boundary_ne_top x₁ h_x1_in_symplectic
    ((congrArg (section_data D Z) hgx').mpr h_log_height_bound_2)
  refine ⟨(over_morphism_component_properties α * g) *ᵥ y₁, is_unit_preserved_under_ring_map y₁ hy₁, h_y_property, ?_⟩
  have e1 := h_red x₁ hx₁
  have e2 := h_red y₁ hy₁.1
  rw [hgx'] at e1
  rw [← e1]
  exact le_of_le_of_eq opaque_X_property_from_group_data (congrArg _ e2)

theorem main_result_assembly_descent_approximation_framework (hTR : lie_algebra_padic_definitions) (k_div_r_nonneg : domain_regular_axiom) (hFI : isomorphism_existence) (h_nonneg_product_13 : number_field_height_bounds_2) (hBC : involution_and_irreducible_submodule) (hHK : unit_action_preservation) : growth_bound_property_descent_approximation_framework := by
  intro D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨inverse_jacobian_column, τB, -, hB⟩ := hBC D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨cH, hH⟩ := hHK n
  have h_regulator_bound : irreducibility_and_nonzero D₀ := h_k_g_snd.exists_decomposition.1
  have hy₀ : y₀ ∈ D₀.X := h_k_g_snd.exists_decomposition.2.2.2
  have cubic_diophantine_bound_for_helper_fn : ∀ (m : ℕ) (i : Fin 2), ∃ c, ∀ D ι X t, irreducibility_and_nonzero D → D.n ≤ n → D.n = m → theta_functoriality D₀ D ι X X →
      root_system_parameters D ι t₀ t → bounded_growth_condition_descent_approximation_framework c D X t i := by
    intro m i
    by_cases hm : ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → sq_matrix D'.n ℚ),
        irreducibility_and_nonzero D' ∧ D'.n ≤ n ∧ D'.n = m ∧ theta_functoriality D₀ D' ι' X' X' ∧ root_system_parameters D' ι' t₀ t'
    · obtain ⟨D', ι', X', t', hS', hn', hm', hbc', hex'⟩ := hm
      obtain ⟨-, -, -, hBi⟩ := hB D' ι' X' t' hS' hn' hbc' hex'
      obtain ⟨poly_eval_hypothesis, h_norm_sq_nonneg, h_bound_97, ⟨P, hPs, hP0, h_closed_ball_prop, hW⟩, -⟩ := hBi i
      have hy' : integrality_conditions_main ι' y₀ ∈ D'.X := hbc'.2.2.2.1 y₀ hy₀
      obtain ⟨B₀, hB₀⟩ := exists_rational_basis_decomposition (t' i)
      have hRA : uniformly_expressible_family D' (over_morphism_component_properties (t' i)) :=
        (hH D' X' hn' hS' hbc'.2.2.2.2.1 B₀ (t' i) (integrality_conditions_main ι' y₀) 0 poly_eval_hypothesis hB₀).1
      obtain ⟨c, hc⟩ := existence_bounded_growth_under_hypotheses hTR k_div_r_nonneg hFI h_nonneg_product_13 D₀ t₀ h_regulator_bound D' ι' X' t' hS' hbc' hex' i (integrality_conditions_main ι' y₀) hy' hRA h_norm_sq_nonneg h_bound_97
        P hPs hP0 h_closed_ball_prop hW
      exact ⟨c, fun D ι X t hS _ hD hbc hex => hc D ι X t hS (hm'.trans hD.symm) hbc hex⟩
    · exact ⟨0, fun D ι X t hS hn hD hbc hex => absurd ⟨D, ι, X, t, hS, hn, hD, hbc, hex⟩ hm⟩
  choose cf hcf using cubic_diophantine_bound_for_helper_fn
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ j, cf m j, (), trivial, fun D ι X t hS hn hbc hex => ?_⟩
  intro B Z k f hk hf i l hl x hx homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_log_height_bound_2
  have hle : cf D.n i ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j := by
    calc cf D.n i ≤ ∑ j, cf D.n j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j :=
        Finset.single_le_sum (f := fun m => ∑ j, cf m j) (fun m _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact bounded_growth_monotone_in_exponent _ _ hle D X t i (hcf D.n i D ι X t hS hn rfl hbc hex) B Z k f hk hf l hl x hx homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_log_height_bound_2

end almost_complex_lattice_automorphic.descent_approximation_framework
