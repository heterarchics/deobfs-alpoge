import Proofs.valuation_bound_algebra
import Proofs.divisor_valuation_degree

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_bounds_and_frames
open reduced_basis_valuation divisor_valuation_degree
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem frame_rank_monotone {E E' : divisor_data k K} (h : ∀ P, E P ≤ E' P) : bounded_element_submodule k E ≤ bounded_element_submodule k E' := by
  intro f hf
  rw [L.valuation_ring_membership k K] at hf ⊢
  exact fun P => val_mono_valuation_algebraic_properties_3 L (hf P) (by linarith [h P])

theorem frame_finrank_monotone {E E' : divisor_data k K} (h : bounded_element_submodule k E ≤ bounded_element_submodule k E') :
    Module.finrank k (bounded_element_submodule k E) ≤ Module.finrank k (bounded_element_submodule k E') := by
  haveI := L.h_finite_dim_7 k K E'
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

theorem frame_zero_is_span_one : bounded_element_submodule k (0 : divisor_data k K) = Submodule.span k {1} := by
  ext f
  rw [L.valuation_ring_membership k K, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := L.valuation_ring_implies_base_2 k K f fun P => by simpa using h P
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩ P
    rw [← Algebra.algebraMap_eq_smul_one]
    simpa using zero_algebraMap L P c

theorem frame_zero_finrank_one : Module.finrank k (bounded_element_submodule k (0 : divisor_data k K)) = 1 := by
  rw [frame_zero_is_span_one L]; exact finrank_span_singleton one_ne_zero

theorem frame_nonempty_valuation_bounds_and_frames : Nonempty (Frame k K) := by
  obtain ⟨x, hx, _⟩ := (inferInstance : alg_closed_char_zero_with_transcendental_ext k K).finite_type_integral_finitely_generated
  have implies_E : ∀ c : k, x ≠ algebraMap k K c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.exists_derivation_unit k K x implies_E
  exact ⟨⟨x, D, hD⟩⟩

theorem frame_R_finrank_eq_bound (X : Frame k K) : Module.finrank k (X.R 1 0) = genus_2 k K := by
  have h := L.linear_dim_growth k K X X.K
  rw [sub_self, frame_zero_finrank_one L, L.rank_formula_3 k K X] at h
  show Module.finrank k (bounded_element_submodule k ((1 : ℤ) • X.K + 0)) = genus_2 k K
  rw [one_smul, add_zero]
  omega

theorem frame_unique_by_x (X Y : Frame k K) (h : X.x = Y.x) : X = Y := by
  have hD := L.derivation_scaling_value k K X.D Y.D X.x X.hD
  rw [h, Y.hD, one_smul] at hD
  obtain ⟨x1, D1, h1⟩ := X
  obtain ⟨C0prime_lower_bound, D2, h2⟩ := Y
  simp only at h hD
  subst h; subst hD; rfl

theorem frame_separating_element (P : valuation_subring_data_reduced_basis_valuation k K) :
    ∃ f : K, element_degree_as_nat k f ≤ genus_2 k K + 1 ∧ ∀ Q : valuation_subring_data_reduced_basis_valuation k K, Q.upper_tail_sup 1 f ↔ Q = P := by
  obtain ⟨X⟩ := frame_nonempty_valuation_bounds_and_frames (k := k) (K := K) L
  let E : divisor_data k K := Finsupp.single P ((genus_2 k K : ℤ) + 1)
  have total_coeff_degree : E.degree_2 = (genus_2 k K : ℤ) + 1 := by
    simp only [E, divisor_data.degree_2]; rw [Finsupp.sum_single_index rfl]
  have h_matrix_eq := L.linear_dim_growth k K X E
  rw [total_coeff_degree] at h_matrix_eq
  have hnot : ¬ bounded_element_submodule k E ≤ Submodule.span k {1} := by
    intro hle
    have h1 := frame_finrank_monotone (k := k) (K := K) L (E := E) (E' := 0)
      (by rwa [frame_zero_is_span_one (k := k) (K := K) L])
    rw [frame_zero_finrank_one (k := k) (K := K) L] at h1
    omega
  obtain ⟨h, hh, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have hreg : ∀ Q, Q ≠ P → 0 ≤ Q.to_fin_conversion h := by
    intro Q hQ
    have := (L.valuation_ring_membership k K E h).mp hh Q
    rcases this with h1 | h1
    · exact absurd h1 height_bound_with_discriminant_height_and_lattice_definitions
    simpa [E, Finsupp.single_apply, hQ, Ne.symm hQ] using h1
  have degree_bound_eq_2 : P.to_fin_conversion h < 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨c, hc'⟩ := L.valuation_ring_implies_base_2 k K h fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]; exact Or.inr hc
      · exact Or.inr (hreg Q hQ)
    apply hn
    rw [hc', Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  refine ⟨h⁻¹, ?_, fun Q => ?_⟩
  · rw [degree_inv_eq L]
    refine (degree_le_iff_integral_bound L h (genus_2 k K + 1)).mpr ⟨E, ?_, ?_, hh⟩
    · rw [Finsupp.le_def]; intro Q
      simp only [E, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    · rw [total_coeff_degree]; push_cast; exact le_refl _
  · rw [valuation_le_iff_valuation_bounds_and_frames L (inv_ne_zero height_bound_with_discriminant_height_and_lattice_definitions), valuation_inv_negates L height_bound_with_discriminant_height_and_lattice_definitions]
    constructor
    · intro h1
      by_contra hQ
      have := hreg Q hQ
      omega
    · rintro rfl; omega

theorem frame_unit_existence (P : valuation_subring_data_reduced_basis_valuation k K) : ∃ u : K, element_degree_as_nat k u ≤ 2 * genus_2 k K + 1 ∧ P.to_fin_conversion u = 1 := by
  haveI : Infinite (valuation_subring_data_reduced_basis_valuation k K) := L.infinitely_many_valuations_2 k K
  obtain ⟨Q, hQ⟩ := exists_ne P
  let E' : divisor_data k K := Finsupp.single Q (2 * (genus_2 k K : ℤ) + 1)
  let E : divisor_data k K := E' - Finsupp.single P 1
  have h_conjugation : E P = -1 := by simp [E, E', Finsupp.single_apply, hQ]
  have sorted_enumeration_tail : ∀ R, E R ≤ E' R := by
    intro R
    have : 0 ≤ Finsupp.single P (1 : ℤ) R := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [E, Finsupp.sub_apply]; linarith
  have h_deriv_degree_le : E'.degree_2 = 2 * (genus_2 k K : ℤ) + 1 := by
    simp only [E', divisor_data.degree_2]; rw [Finsupp.sum_single_index rfl]
  have total_coeff_degree : E.degree_2 = 2 * (genus_2 k K : ℤ) := by
    simp only [E, divisor_data.degree_2]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  have hnb := L.rank_decrease k K E P (by rw [total_coeff_degree])
  have hnot : ¬ bounded_element_submodule k E ≤ bounded_element_submodule k (E - Finsupp.single P 1) := by
    intro hle; have := frame_finrank_monotone L hle; omega
  obtain ⟨u, hu, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hu0 : u ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have h1 : 1 ≤ P.to_fin_conversion u := by
    rcases (L.valuation_ring_membership k K E u).mp hu P with h | h
    · exact absurd h hu0
    rw [h_conjugation] at h; omega
  have h2 : P.to_fin_conversion u < 2 := by
    by_contra hc
    push_neg at hc
    apply hn
    rw [L.valuation_ring_membership k K]
    intro R
    by_cases hR : R = P
    · rw [hR]; right
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl, h_conjugation]; omega
    · have := (L.valuation_ring_membership k K E u).mp hu R
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hR), sub_zero]
      exact this
  refine ⟨u, ?_, by omega⟩
  refine (degree_le_iff_integral_bound L u _).mpr ⟨E', ?_, ?_, frame_rank_monotone L sorted_enumeration_tail hu⟩
  · rw [Finsupp.le_def]; intro R
    simp only [E', Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  · rw [h_deriv_degree_le]; push_cast; exact le_refl _

theorem frame_membership_characterization (X : Frame k K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k K, ∃ u : K, P.to_fin_conversion u = 1 ∧ P.upper_tail_sup 0 (φ / X.D u ^ w) := by
  have key : ∀ (P : valuation_subring_data_reduced_basis_valuation k K) (u : K), P.to_fin_conversion u = 1 →
      (P.upper_tail_sup (-((w : ℤ) * X.K P)) φ ↔ P.upper_tail_sup 0 (φ / X.D u ^ w)) := by
    intro P u hu
    obtain ⟨dual_basis_pair_for_submodule, h_dual_deriv_3⟩ := L.exists_derivation_unit k K u (unit_not_scalar L hu)
    have hsplit : X.D X.x = X.D u * dual_basis_pair_for_submodule X.x := by
      have h := L.derivation_scaling_value k K dual_basis_pair_for_submodule X.D u h_dual_deriv_3
      conv_lhs => rw [h]
      rw [Derivation.smul_apply, smul_eq_mul]
    rw [X.hD] at hsplit
    have kernel_nonzero : X.D u ≠ 0 := left_ne_zero_of_mul_eq_one hsplit.symm
    have hK := L.frame_k_formula k K X P u hu
    by_cases h0 : φ = 0
    · subst h0; simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    rw [valuation_le_iff_valuation_bounds_and_frames L h0, valuation_le_iff_valuation_bounds_and_frames L (div_ne_zero h0 (pow_ne_zero _ kernel_nonzero)),
      valuation_div_subtracts L h0 (pow_ne_zero _ kernel_nonzero), valuation_nat_pow_scales L kernel_nonzero, hK]
    simp only [mul_neg, neg_neg]
    constructor <;> intro h <;> linarith
  show φ ∈ bounded_element_submodule k ((w : ℤ) • X.K + 0) ↔ _
  rw [L.valuation_ring_membership k K]
  constructor
  · intro h P
    obtain ⟨u, hu⟩ := L.h_val_surjective k K P
    exact ⟨u, hu, (key P u hu).mp (by simpa using h P)⟩
  · intro h P
    obtain ⟨u, hu, h1⟩ := h P
    simpa using (key P u hu).mpr h1

end bounded_height_framework.algebraic_independence_bounding.valuation_bounds_and_frames
