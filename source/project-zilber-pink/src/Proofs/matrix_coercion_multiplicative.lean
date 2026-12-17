import Mathlib
import Proofs.quadratic_form_bounds_7
import Proofs.tau_matrix_decomposition
import Proofs.symplectic_mobius_action
import Proofs.matrix_tor_preserves
import Proofs.lie_algebra_pos_def
import Proofs.lie_cone_orbit_closure
import Proofs.lie_ideal_conjugation
import Proofs.quadratic_form_bounds_6
import Proofs.kronecker_span_surjectivity
import Proofs.lie_algebra_commutator_symplectic
import Proofs.finite_lie_centers

set_option autoImplicit false
namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toR_map_int_cast (M : matrix_over g ℤ) : toR (omega_is_good M) = int_matrix_to_real_matrix_quadratic_form_bounds M := by
  ext i j; simp [toR, omega_is_good, int_matrix_to_real_matrix_quadratic_form_bounds]

private lemma determinant_mul_lie_lattice_entry_bounds (A B : matrix_over g ℤ) : int_matrix_to_real_matrix_quadratic_form_bounds (A * B) = int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds B := by
  ext i j; simp [int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.mul_apply]

private lemma int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := by
  ext i j; simp [omega_is_good, Matrix.mul_apply]

private lemma toR_preserves_matrix_mul (A B : matrix_over g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma determinant_of_identity : int_matrix_to_real_matrix_quadratic_form_bounds (1 : matrix_over g ℤ) = 1 := by
  ext i j; simp [int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.one_apply]

private lemma ring_hom_one_matrix_quadratic_form_bounds_2 : omega_is_good (1 : matrix_over g ℤ) = 1 := by
  ext i j; simp [omega_is_good, Matrix.one_apply]

private lemma int_matrix_transpose_commutes (A : matrix_over g ℤ) : int_matrix_to_real_matrix_quadratic_form_bounds Aᵀ = (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ := by
  ext i j; simp [int_matrix_to_real_matrix_quadratic_form_bounds]

private lemma integral_to_real_matrix : int_matrix_to_real_matrix_quadratic_form_bounds (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.J, Matrix.one_apply]

private lemma unit_mul_inv (γ : multiplicative_submultiplicative g) : γ.1 * (γ⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel γ)

private lemma unit_inv_mul (γ : multiplicative_submultiplicative g) : (γ⁻¹).1 * γ.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel γ)

private lemma rational_clear_denominator (q : matrix_over g ℚ) : ∃ (d : ℕ) (z : matrix_over g ℤ), 0 < d ∧ omega_is_good z = (d : ℚ) • q := by
  classical
  let d : ℕ := ∏ p, ∏ r, (q p r).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun r _ => (q p r).den_pos
  refine ⟨d, Matrix.of fun p r => ((d / (q p r).den : ℕ) : ℤ) * (q p r).num, hd, ?_⟩
  ext p r
  have hdvd : (q p r).den ∣ d := dvd_trans (Finset.dvd_prod_of_mem (fun r => (q p r).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun p => ∏ r, (q p r).den) (Finset.mem_univ p))
  have hden : ((q p r).den : ℚ) ≠ 0 := by exact_mod_cast (q p r).den_ne_zero
  have hk : ((d / (q p r).den : ℕ) : ℚ) = (d : ℚ) / (q p r).den := Nat.cast_div hdvd hden
  simp only [omega_is_good, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hk]
  rw [← Rat.mul_den_eq_num]
  field_simp

private lemma lie_algebra_finite_span (𝔷 : Lie g) : ∃ F₀ : Finset (matrix_over g ℤ), (∀ z ∈ F₀, int_matrix_to_real_matrix_quadratic_form_bounds z ∈ real_span_lie 𝔷) ∧
    real_span_lie 𝔷 ≤ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' (F₀ : Set (matrix_over g ℤ))) := by
  classical
  let S : Set (matrix_over g ℤ) := {z | omega_is_good z ∈ 𝔷}
  have hle : real_span_lie 𝔷 ≤ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, z, hd, hz⟩ := rational_clear_denominator q
    have h_witness_4 : z ∈ S := by
      show omega_is_good z ∈ 𝔷
      rw [hz]; exact 𝔷.smul_mem _ hq
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have : int_matrix_to_real_matrix_quadratic_form_bounds z = (d : ℝ) • toR q := by
      rw [← toR_map_int_cast, hz]; ext i j; simp [toR]
    have h2 : toR q = (d : ℝ)⁻¹ • int_matrix_to_real_matrix_quadratic_form_bounds z := by rw [this, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    show toR q ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, h_witness_4, rfl⟩)
  have hfg : (Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', h_fg_span, h_fg_finset⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F₀, subset_image_witness, subset_image_proof⟩ := Finset.subset_set_image_iff.1 h_fg_span
  refine ⟨F₀, fun z hz => ?_, ?_⟩
  · rw [← toR_map_int_cast]; exact Submodule.subset_span ⟨omega_is_good z, subset_image_witness hz, rfl⟩
  · rw [← Finset.coe_image, subset_image_proof, ← h_fg_finset]; exact hle


private lemma symplectic_conjugation_identity_matrix_quadratic_form_bounds (γ : multiplicative_submultiplicative g) :
    J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = (int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1)ᵀ * J (Fin g) ℝ := by
  have hT : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := by
    exact SymplecticGroup.mem_iff'.1 γ.2
  have hR : (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ * J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = J (Fin g) ℝ := by
    have := congrArg int_matrix_to_real_matrix_quadratic_form_bounds hT
    simpa only [determinant_mul_lie_lattice_entry_bounds, int_matrix_transpose_commutes, integral_to_real_matrix] using this
  have hGH : int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 = 1 := by rw [← determinant_mul_lie_lattice_entry_bounds, unit_mul_inv, determinant_of_identity]
  calc J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = (int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1)ᵀ * J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 := by
        rw [hGH, transpose_one, Matrix.one_mul]
    _ = (int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1)ᵀ * ((int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ * J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ.1) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]

private lemma conjugation_transform_laws (γ : multiplicative_submultiplicative g) (τ : triplet_structure g) (hτ : τ ∈ symm_implies g) :
    cast_to_complex (multiplicative_action_instance γ.1 τ) = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * cast_to_complex τ * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 ∧
      neg_j_times_tau (multiplicative_action_instance γ.1 τ) = (int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1)ᵀ * neg_j_times_tau τ * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 := by
  obtain ⟨hact, exists_integer_valued_element_sharing_kernel, -, hQ⟩ := helper_lemma g
  have hα := (exists_integer_valued_element_sharing_kernel γ).1
  have hcx : cast_to_complex (multiplicative_action_instance γ.1 τ) = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * cast_to_complex τ * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 := by
    rw [hact, ((hQ _ hα).2 τ hτ).2.1, toR_map_int_cast,
      Matrix.inv_eq_right_inv (by rw [← determinant_mul_lie_lattice_entry_bounds, unit_mul_inv, determinant_of_identity])]
  refine ⟨hcx, ?_⟩
  rw [neg_j_times_tau, neg_j_times_tau, hcx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, symplectic_conjugation_identity_matrix_quadratic_form_bounds]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

private lemma trace_invariant_under_conjugation_matrix_quadratic_form_bounds (G H Q Z : matrix_over g ℝ) (hHG : H * G = 1) :
    ((G * Z * H)ᵀ * (Hᵀ * Q * H) * (G * Z * H) * (G * Q⁻¹ * Gᵀ)).trace =
      (Z * (Q⁻¹ * Zᵀ * Q)).trace := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : matrix_over g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have matrix_left_inverse_2 : ∀ X : matrix_over g ℝ, H * (G * X) = X := fun X => by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT', matrix_left_inverse_2]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
  rw [show Zᵀ * (Q * (Z * Q⁻¹)) = (Zᵀ * Q) * (Z * Q⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma matrix_product_simplification (G H Q Z : matrix_over g ℝ) (hHG : H * G = 1) :
    G * Q⁻¹ * Gᵀ * (G * Z * H)ᵀ * (Hᵀ * Q * H) = G * (Q⁻¹ * Zᵀ * Q) * H := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : matrix_over g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT']

theorem main_result_finite_level_set : axiom_finite_level_set := by
  intro g c 𝔩 τ₀ hc hN
  classical
  have h_tau0_nonneg : τ₀ ∈ symm_implies g := hN.1
  obtain ⟨-, -, ⟨N, h_aeval_nonzero⟩, -, ⟨A₀, hA₀, hcomm⟩, -⟩ := lie_algebra_invariant_properties_main g 𝔩 τ₀ hN
  obtain ⟨-, -, -, h_derived_series_le, -⟩ := gl_secondary_theorem g
  obtain ⟨𝔷, -, h_z_exists_2⟩ := h_derived_series_le (𝔩 : Set (matrix_over g ℚ))
  obtain ⟨F₀, f_zero, det_result⟩ := lie_algebra_finite_span 𝔷
  have h_to_zmod_mem : ∀ B ∈ 𝔩, toR B ∈ real_span_lie 𝔩 := fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩
  have commute_bound : ∀ Y : matrix_over g ℝ, (∀ B ∈ 𝔩, Y * toR B = toR B * Y) →
      ∃ b : (↑(F₀ : Set (matrix_over g ℤ))) → ℝ, ∑ i, b i • int_matrix_to_real_matrix_quadratic_form_bounds i.1 = Y := fun Y hY =>
    (Fintype.mem_span_image_iff_exists_fun ℝ).1 (det_result ((h_z_exists_2 Y).2 hY))
  have commute_with_lie_algebra : ∀ z ∈ F₀, ∀ B ∈ 𝔩, int_matrix_to_real_matrix_quadratic_form_bounds z * toR B = toR B * int_matrix_to_real_matrix_quadratic_form_bounds z := fun z hz =>
    (h_z_exists_2 _).1 (f_zero z hz)
  obtain ⟨a, ha⟩ := commute_bound (cast_to_complex τ₀ - A₀) fun B hB => (hcomm _ (h_to_zmod_mem B hB)).1
  let adj : matrix_over g ℤ → matrix_over g ℝ := fun z => (neg_j_times_tau τ₀)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds z)ᵀ * neg_j_times_tau τ₀
  let ν : ℝ := 1 + ∑ z ∈ F₀, |(int_matrix_to_real_matrix_quadratic_form_bounds z * adj z).trace|
  have hν : 0 < ν := by positivity
  have h_sum_height_bound : ∀ z ∈ F₀, (int_matrix_to_real_matrix_quadratic_form_bounds z * adj z).trace ≤ ν := fun z hz =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |(int_matrix_to_real_matrix_quadratic_form_bounds z * adj z).trace|)
      (fun _ _ => abs_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨c', hc', alg_dep_matroid_closure⟩ := root_counting_bound_unconditional g c hc
  obtain ⟨C, hC⟩ := span_surjectivity_main_result (fin_g_coproduct g) c' hc'
  let K : ℤ := ⌈C * ν⌉
  let E : Set ((↑(F₀ : Set (matrix_over g ℤ))) → matrix_over g ℤ) :=
    Set.pi Set.univ fun _ => {M | ∀ p q, M p q ∈ Set.Icc (-K) K}
  have hE : E.Finite := by
    refine Set.Finite.pi fun _ => ?_
    exact (Set.Finite.pi (t := fun _ : fin_g_coproduct g => Set.pi Set.univ fun _ : fin_g_coproduct g => Set.Icc (-K) K)
      fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset fun M hM p _ q _ => hM p q
  let unit_congruence_pair : ((↑(F₀ : Set (matrix_over g ℤ))) → matrix_over g ℤ) → matrix_over g ℝ := fun e => ∑ i, a i • int_matrix_to_real_matrix_quadratic_form_bounds (e i)
  let expression_valuation_geometric_conditions_7 : Lie g × matrix_over g ℝ → Set (triplet_structure g) := fun p => {σ ∈ symm_implies g | cast_to_complex σ - p.2 ∈ real_span_lie p.1}
  refine (((finite_centers_finite_main_result g c N hc).prod (hE.image unit_congruence_pair)).image expression_valuation_geometric_conditions_7).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, _, ⟨τ, h_mem_pair_2, rfl⟩, hσ⟩
  have hτ : τ ∈ symm_implies g := h_mem_pair_2.1
  obtain ⟨hact, exists_integer_valued_element_sharing_kernel, -, -⟩ := helper_lemma g
  have hα : omega_is_good γ.1 ∈ symplecticGroup (Fin g) ℚ := (exists_integer_valued_element_sharing_kernel γ).1
  have hGH : int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 = 1 := by rw [← determinant_mul_lie_lattice_entry_bounds, unit_mul_inv, determinant_of_identity]
  have hHG : int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = 1 := by rw [← determinant_mul_lie_lattice_entry_bounds, unit_inv_mul, determinant_of_identity]
  have house_inv_bound : (omega_is_good γ.1)⁻¹ = omega_is_good (γ⁻¹).1 :=
    Matrix.inv_eq_right_inv (by rw [← int_to_rat_mul, unit_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2])
  obtain ⟨h_last_hyp_3, -, symplectic_preserves_slices⟩ := symplectic_group_preserves_slices g (omega_is_good γ.1) hα
  obtain ⟨coset_elem, h_exists_7⟩ := h_last_hyp_3 𝔩
  obtain ⟨-, h_partition_2, third_component_8⟩ := symplectic_preserves_slices 𝔩 coset_elem h_exists_7
  have hconj : ∀ Y ∈ real_span_lie 𝔩, int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * Y * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 ∈ real_span_lie coset_elem := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : omega_is_good γ.1 * B * (omega_is_good γ.1)⁻¹ ∈ coset_elem := (h_exists_7 B).1 hB
      have h2 : toR (omega_is_good γ.1 * B * (omega_is_good γ.1)⁻¹) = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * toR B * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 := by
        rw [toR_preserves_matrix_mul, toR_preserves_matrix_mul, house_inv_bound, toR_map_int_cast, toR_map_int_cast]
      show int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * toR B * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 ∈ real_span_lie coset_elem
      rw [← h2]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ r hx
  have valuation_filtration_l : compatible_tau_lie 𝔩 τ := ((slice_set_lattice_properties_result g 𝔩 τ₀ hN).2.1 τ h_mem_pair_2).1
  obtain ⟨-, conj_law⟩ := conjugation_transform_laws γ τ hτ
  have differentiability_of_matrix_determinant : (neg_j_times_tau τ).det = 1 := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ).2.2.2.1
  have inv_mul_eq_one_2 : (neg_j_times_tau τ)⁻¹ * neg_j_times_tau τ = 1 := Matrix.nonsing_inv_mul _ (by rw [differentiability_of_matrix_determinant]; exact isUnit_one)
  have inverse_tau_transform : (neg_j_times_tau (multiplicative_action_instance γ.1 τ))⁻¹ = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * (neg_j_times_tau τ)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ := by
    rw [conj_law]
    refine Matrix.inv_eq_left_inv ?_
    have hT : (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ * (int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ, hT, Matrix.one_mul, ← Matrix.mul_assoc (neg_j_times_tau τ)⁻¹, inv_mul_eq_one_2,
      Matrix.one_mul, hGH]
  have valuation_subring_integrality_7 : ∀ i : (↑(F₀ : Set (matrix_over g ℤ))),
      (∀ B ∈ 𝔩, adj i.1 * toR B = toR B * adj i.1) ∧ (neg_j_times_tau τ)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds i.1)ᵀ * neg_j_times_tau τ = adj i.1 :=
    fun i => by
      obtain ⟨h1, h2⟩ := central_element_conjugation_invariance_holds g 𝔩 τ₀ (int_matrix_to_real_matrix_quadratic_form_bounds i.1) hN (commute_with_lie_algebra i.1 i.2)
      exact ⟨h1, h2 τ h_mem_pair_2⟩
  let 𝒜 : Set (matrix_over g ℤ) := Set.range fun i : (↑(F₀ : Set (matrix_over g ℤ))) => γ.1 * i.1 * (γ⁻¹).1
  have quadratic_form_mul : ∀ z : matrix_over g ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * z * (γ⁻¹).1) = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * int_matrix_to_real_matrix_quadratic_form_bounds z * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 :=
    fun z => by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds]
  have pred_trace : ∀ A ∈ 𝒜, ((int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * neg_j_times_tau (multiplicative_action_instance γ.1 τ) * int_matrix_to_real_matrix_quadratic_form_bounds A * (neg_j_times_tau (multiplicative_action_instance γ.1 τ))⁻¹).trace ≤ ν := by
    rintro _ ⟨i, rfl⟩
    rw [inverse_tau_transform, conj_law, quadratic_form_mul, trace_invariant_under_conjugation_matrix_quadratic_form_bounds _ _ _ _ hHG, (valuation_subring_integrality_7 i).2]
    exact h_sum_height_bound i.1 i.2
  have hadj : ∀ A ∈ 𝒜, (neg_j_times_tau (multiplicative_action_instance γ.1 τ))⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * neg_j_times_tau (multiplicative_action_instance γ.1 τ) ∈
      Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' 𝒜) := by
    rintro _ ⟨i, rfl⟩
    rw [inverse_tau_transform, conj_law, quadratic_form_mul, matrix_product_simplification _ _ _ _ hHG, (valuation_subring_integrality_7 i).2]
    obtain ⟨b, hb⟩ := commute_bound (adj i.1) (valuation_subring_integrality_7 i).1
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← quadratic_form_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨(coset_elem, unit_congruence_pair fun i => γ.1 * i.1 * (γ⁻¹).1), ⟨⟨h_partition_2 γ rfl N h_aeval_nonzero, multiplicative_action_instance γ.1 τ, hσ, ?_⟩,
    _, ?_, rfl⟩, ?_⟩
  · rw [hact]; exact (third_component_8 τ hτ).1 valuation_filtration_l
  · intro i _ p q
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := hC (neg_j_times_tau (multiplicative_action_instance γ.1 τ)) _ ν 𝒜 (alg_dep_matroid_closure _ hσ).1 hν pred_trace _ ⟨i, rfl⟩ (hadj _ ⟨i, rfl⟩) p q
    have h := abs_le.1 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hW : unit_congruence_pair (fun i => γ.1 * i.1 * (γ⁻¹).1) = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * (cast_to_complex τ₀ - A₀) * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 := by
      simp only [unit_congruence_pair, ← ha, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, quadratic_form_mul]
    have h_zero_locus_prop : multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ = shifted_set coset_elem (mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) τ₀) := by
      rw [← (third_component_8 τ₀ h_tau0_nonneg).2.2.2.1]
      exact Set.image_congr fun x _ => hact _ _
    obtain ⟨conj_witness, -⟩ := conjugation_transform_laws γ τ₀ h_tau0_nonneg
    have h_symplectic_cocycle : cast_to_complex (mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) τ₀) = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * cast_to_complex τ₀ * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 := by
      rw [← hact]; exact conj_witness
    have hA' := hconj A₀ hA₀
    rw [h_zero_locus_prop]
    ext σ'
    simp only [expression_valuation_geometric_conditions_7, shifted_set, Set.mem_ofPred_eq, hW, h_symplectic_cocycle]
    have hsplit : cast_to_complex σ' - int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * (cast_to_complex τ₀ - A₀) * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 =
        (cast_to_complex σ' - int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * cast_to_complex τ₀ * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1) + int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * A₀ * int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (real_span_lie coset_elem).sub_mem h2 hA'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (real_span_lie coset_elem).add_mem h2 hA'⟩

end matrix_quadratic_form_bounds
