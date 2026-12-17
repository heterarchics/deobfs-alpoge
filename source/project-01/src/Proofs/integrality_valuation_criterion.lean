module
public import Proofs.exterior_power_integrality
public import Proofs.derivation_valuation_ring
public import Proofs.valuation_subring_uniqueness_3
public import Proofs.valuation_weight_link

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open NumberField IsDedekindDomain smooth_frame_approximation_height_bounds Dual
open scoped NNReal ENNReal nonZeroDivisors

namespace integrality_criterion_valuation

theorem subalgebra_valuation_dichotomy {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : Subalgebra (𝓞 L) K) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) :
    (∀ c : L, algebraMap L K c ∈ O) ∨
      ∃ w : HeightOneSpectrum (𝓞 L), ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
  classical
  by_cases h : ∀ c : L, algebraMap L K c ∈ O
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨c₀, hc₀⟩ := h
  let V : ValuationSubring L := (valuation_height_one_bounds.valuation_subring_of_field_extension O hO).comap (algebraMap L K)
  have hV : ∀ c, c ∈ V ↔ algebraMap L K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap]
    exact Iff.rfl
  have hint : ∀ r : 𝓞 L, (r : L) ∈ V := fun r => by
    rw [hV, ← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  let p : Ideal (𝓞 L) :=
    { carrier := {r | V.valuation (algebraMap (𝓞 L) L r) < 1}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
        exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hx ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hint c))) hx }
  have hp : ∀ r : 𝓞 L, r ∈ p ↔ V.valuation (r : L) < 1 := fun r => Iff.rfl
  have h_continuous_16 : ∀ x y : 𝓞 L, ((x * y : 𝓞 L) : L) = (x : L) * (y : L) := fun x y => map_mul (algebraMap (𝓞 L) L) x y
  have hprime : p.IsPrime := by
    refine ⟨fun h1 => ?_, fun {x y} hxy => ?_⟩
    · have := (hp 1).1 (h1 ▸ Submodule.mem_top)
      simp at this
    · rw [hp, h_continuous_16, map_mul] at hxy
      by_contra kernel_nonzero
      push_neg at kernel_nonzero
      rw [hp, hp, not_lt, not_lt] at kernel_nonzero
      have hx1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint x)) kernel_nonzero.1
      have hy1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint y)) kernel_nonzero.2
      rw [hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have kernel_nonzero : p ≠ ⊥ := by
    intro hbot
    apply hc₀
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ c₀
    dsimp only at hrd
    rw [← hrd, ← hV, IsFractionRing.mk'_eq_div]
    have moller_character_formula : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have moller_column_decomposition : V.valuation ((d : 𝓞 L) : L) = 1 := by
      refine le_antisymm ((V.valuation_le_one_iff _).2 (hint _)) (not_lt.1 fun hlt => moller_character_formula ?_)
      have : (d : 𝓞 L) ∈ p := (hp _).2 hlt
      rw [hbot] at this
      exact this
    rw [div_eq_mul_inv]
    refine V.mul_mem _ _ (hint r) ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, moller_column_decomposition, inv_one]
  let w : HeightOneSpectrum (𝓞 L) := ⟨p, hprime, kernel_nonzero⟩
  refine ⟨w, fun c => ?_⟩
  rw [← hV]
  refine smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension.valuation_subring_uniqueness_main L w V hint (fun r hr x hx hrx => ?_) c
  have h1 : V.valuation ((r : L) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)) ((hp r).1 hr)
  rw [hrx, map_one] at h1
  exact lt_irrefl _ h1

theorem integrality_criterion_integrality_criterion_valuation (hF : dual_structure_bundle) {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra dual_algebraic_closure_Q F] (a : L →+* dual_algebraic_closure_Q) (ψ : K →+* F) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : proper_flat_pullback_cover_structure a ψ) {g : ℕ} (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (n : ℕ) (hn : ∀ s : ultrametric_data, s.v n * dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1)
    (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (hO : is_adic_ring_condition L O)
    (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) :
    differential_form_generated_by L (O : Set K) (algebraMap L K (n : L) • m.canonical_kahler_generator L K) := by
  obtain ⟨hxb, -⟩ := (hF.dual_module_height_product_formula_statement L K g).1 m
  obtain ⟨T, hT⟩ := valuation_height_one_bounds.transcendence_basis_valuation_bound_valuation_height_one_bounds_2 L K g w O (fun j => (m.coord j : K))
    m.isTranscendenceBasis hO hw
  have h_t_upper : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L T := ((hF.dual_frame_determinant_characterization_dual_height_bound_instances L K g (fun j => (m.coord j : K))).2.2 hxb).2.1 T hT.indep
  obtain ⟨h_iso_2, h_partition_cover, -⟩ := ((hF.dual_frame_determinant_characterization_dual_height_bound_instances L K g T).2.2 h_t_upper).1 (m.canonical_kahler_generator L K)
  obtain ⟨s, hs⟩ := (hF.dual_number_field_splitting_statement L a).1 w
  obtain ⟨v, hvp, hvf, h_val_psi_iff⟩ := hF.dual_valuation_existence_dual_height_bound_instances L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g s w O T hs hT h_t_upper
  have group_convolution_form : m.canonical_kahler_generator L K = eval_2 L (m.coeff : K) (fun j => (m.coord j : K)) := by
    simp [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, eval_2]
  have hrel := (hF.dual_wronskian_transfer_dual_height_bound_instances L K dual_algebraic_closure_Q F a ψ g 2 ![(m.coeff : K), -h_iso_2] ![fun j => (m.coord j : K), T] nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← group_convolution_form, h_partition_cover]
    simp [eval_2, neg_smul])
  rw [Fin.sum_univ_two] at hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hrel
  have entropy_inv_eq : eval_2 dual_algebraic_closure_Q (ψ m.coeff) (fun j => ψ (m.coord j)) = eval_2 dual_algebraic_closure_Q (ψ h_iso_2) (ψ ∘ T) := by
    rw [← sub_eq_zero, ← hrel]
    simp [eval_2, neg_smul, sub_eq_add_neg]
  have hnorm : dual_form_representable s v (eval_2 dual_algebraic_closure_Q (ψ m.coeff) (fun j => ψ (m.coord j))) (v (ψ h_iso_2)) :=
    ⟨hvp, ψ ∘ T, ψ h_iso_2, hvf, entropy_inv_eq, rfl⟩
  have hle : ((v (ψ h_iso_2) : ℝ≥0) : ℝ≥0∞) ≤ dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    unfold dual_supremum_level
    exact le_iSup_of_le v (le_iSup_of_le (v (ψ h_iso_2)) (le_iSup_of_le hnorm le_rfl))
  have hmul : ((s.v n * v (ψ h_iso_2) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.coe_mul]
    exact (mul_le_mul' le_rfl hle).trans (hn s)
  have hv1 : v (ψ (algebraMap L K (n : L) * h_iso_2)) ≤ 1 := by
    have log_lead_exists : ψ (algebraMap L K (n : L)) = algebraMap dual_algebraic_closure_Q F (n : dual_algebraic_closure_Q) := by simp
    rw [map_mul, log_lead_exists, map_mul, hvp.const]
    exact_mod_cast hmul
  have hmem : algebraMap L K (n : L) * h_iso_2 ∈ O := (h_val_psi_iff _).2 hv1
  rw [h_partition_cover, eval_2, smul_smul]
  refine ⟨1, ![algebraMap L K (n : L) * h_iso_2], ![T], fun j => ⟨?_, fun i => ?_⟩, by simp⟩
  · fin_cases j
    simpa using hmem
  · fin_cases j
    simpa using hT.mem i

theorem integral_closure_smul_mul {L K S : Type} [Field L] [Field K] [Algebra L K] [CommRing S] [Algebra S K] {g : ℕ}
    {O : Subalgebra S K} {t : K}
    (ht : t ∈ O) {ω : ⋀[K]^g Ω[K⁄L]} (h : differential_form_generated_by L (O : Set K) ω) : differential_form_generated_by L (O : Set K) (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨mul_mem ht (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem main_result_from_generators (hgen : coefficient_integrality_property_integrality_criterion_valuation) : correlation_vanishing_implies_nonzero_coefficient := by
  intro hF h_reduction_bound L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m hcov
  have h_ratio_well_def := fun O hO hc => hgen hF L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m O hcov hO hc
  by_cases hs : Nonempty ultrametric_data
  · obtain ⟨s⟩ := hs
    obtain ⟨n, hn, hnb⟩ := (h_reduction_bound F s g (ψ m.coeff) (fun j => ψ (m.coord j))).2 hcov
    refine ⟨(n : L), fun O hO _ => ?_, by exact_mod_cast hn.ne'⟩
    rcases subalgebra_valuation_dichotomy O hO.1 with hc | ⟨w, hw⟩
    · exact integral_closure_smul_mul (hc n) (h_ratio_well_def O hO hc)
    · exact integrality_criterion_integrality_criterion_valuation hF a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat m n hnb w O hO hw
  · refine ⟨1, fun O hO _ => ?_, one_ne_zero⟩
    rcases subalgebra_valuation_dichotomy O hO.1 with hc | ⟨w, _⟩
    · rw [map_one, one_smul]
      exact h_ratio_well_def O hO hc
    · exact absurd ⟨((hF.dual_number_field_splitting_statement L a).1 w).choose⟩ hs

end integrality_criterion_valuation

public theorem main_result_public_valuation_independence_main_theorems : correlation_vanishing_implies_nonzero_coefficient :=
  integrality_criterion_valuation.main_result_from_generators integrality_criterion_valuation.coefficient_integrality_unconditional

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
