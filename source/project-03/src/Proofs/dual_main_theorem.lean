module
public import Proofs.dual_nontriviality
public import Proofs.domain_integrality

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open Module NumberField smooth_frame_approximation_height_bounds

namespace dual_existence_vanishing

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem dual_existence_trivial_case (a : K →+* dual_algebraic_closure_Q) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* dual_algebraic_closure_Q, proper_flat_pullback_cover_structure a ψ ∧ lattice_matrix_approximation (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* dual_algebraic_closure_Q := a.comp e.symm.toRingHom
  have h_psi_alg_map : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have psi_zero_eq : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => h_psi_alg_map k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap dual_algebraic_closure_Q dual_algebraic_closure_Q).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent dual_algebraic_closure_Q (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent dual_algebraic_closure_Q (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    haveI : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero psi_zero_eq, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [eval_2, inv_mul_cancel₀ psi_zero_eq]

section section_name_36

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F]
  {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F} {g : ℕ}

theorem dual_coefficient_evaluation (hL : germ_adjoin_finite_dim) (hB : dual_field_transfer) (hψ : proper_flat_pullback_cover_structure a ψ) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (σ : dual_algebraic_closure_Q →+* ℂ) : m.embedding_weight_integral (σ.comp a) = dual_min_weight σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have kernel_nonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis kernel_nonzero σ).symm

theorem dual_vanishing_condition (hL : germ_adjoin_finite_dim) (hB : dual_field_transfer) (hψ : proper_flat_pullback_cover_structure a ψ) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (hm : m.place_good_condition) : is_integral_over_adjoin (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have kernel_nonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr kernel_nonzero, fun σ => ?_⟩
  rw [← dual_coefficient_evaluation hL hB hψ m σ]
  exact hm _

end section_name_36

end dual_existence_vanishing

public theorem dual_main_theorem_extended_conclusion : dual_extended_conclusion := by
  intro a_jl_decomposition hAB orbit_separation hN local_smoothness main_result_ref h_log_le_2 R C C' morphism_evaluation_at_points hLog K _ A m hm
  obtain ⟨S, hS⟩ := (local_smoothness K A).2
  have bound_monotone_exponent := hLog 0 K A S hS m hm
  have hcov : ∃ (F : Type) (_ : Field F) (_ : Algebra dual_algebraic_closure_Q F) (ψ : A.functionField_abelian_scheme_morphisms →+* F),
      proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ ∧ lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rcases Nat.eq_zero_or_pos A.dim with h0 | hg
    · have hs := ((local_smoothness K A).1 h0).2
      have kernel_nonzero : (m.coeff : A.functionField_abelian_scheme_morphisms) ≠ 0 := by simpa using m.coeff_ne_zero
      obtain ⟨ψ, hψ, hc⟩ := dual_existence_vanishing.dual_existence_trivial_case (algebraMap K dual_algebraic_closure_Q) hs h0 _
        (fun j => (m.coord j : A.functionField_abelian_scheme_morphisms)) kernel_nonzero
      exact ⟨dual_algebraic_closure_Q, inferInstance, inferInstance, ψ, hψ, hc⟩
    · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := morphism_evaluation_at_points 0 K A
      obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, h_existence_witness, h_obtain_2, h_frobenius_prop, _c, hψ, homogeneous_submodule_as_span, -⟩ :=
        hN A.dim μ 2 two_pos K A (algebraMap K dual_algebraic_closure_Q) τ u W T hg hμ even_two hτ hW hu hzar
      have hreg := dual_existence_vanishing.dual_vanishing_condition a_jl_decomposition hAB hψ m hm
      obtain ⟨c₁, hc₁⟩ := (homogeneous_submodule_as_span.2.2 _ _).1 hreg
      exact ⟨F, inferInstance, inferInstance, ψ, hψ,
        orbit_separation.1 F F (AlgHom.id dual_algebraic_closure_Q F) A.dim φ₀ x₀ _ _ c₁ homogeneous_submodule_as_span.2.1 hc₁⟩
  obtain ⟨F, _, _, ψ, hψ, hc⟩ := hcov
  have hbot := main_result_ref K A.functionField_abelian_scheme_morphisms F (algebraMap K dual_algebraic_closure_Q) ψ hψ A.dim m hm hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have htop : m.adjusted_height ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) bound_monotone_exponent
  refine ⟨m.adjusted_height.toReal / finrank ℚ K, ?_, fun H hH => ?_⟩
  · have h : (finrank ℚ K : ℝ) * (m.adjusted_height.toReal / finrank ℚ K) = m.adjusted_height.toReal := by
      field_simp
    rw [h, EReal.coe_toReal htop hbot]
  · have hlb := h_log_le_2 A.dim K A.functionField_abelian_scheme_morphisms m H
      (fun y hy => integrality_range_property_theorem K A y hy.isIntegral) hm hH
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hlb
    rw [div_le_iff₀ hd]
    linarith

end bounded_height_framework.gaussian_theta_transformations.Dual
