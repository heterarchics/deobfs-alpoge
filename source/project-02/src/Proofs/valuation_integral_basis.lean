import Proofs.base_change_admissible

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data.integral_basis_valuation

open bounded_height_framework.height_bound_conjectures_2 bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

private theorem valuation_le_one_iff_maximal_ideal {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem subalgebra_integral_basis_existence (cells : pair_with_step_bound) {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 0 < g)
    {A : Subalgebra F F⸨X⸩} (hA : smooth_subalgebra_with_pole_count g A) {w : FinitePlace F} {ι : A →ₐ[F] F⸨X⸩} {μ : F}
    {O : Subring F} {B : Subalgebra O A} (hB : is_admissible_data_valuation_base_change g w.1 ι μ B) :
    ∃ E : step_function_structure_matrix_step_filtration_foundations F g, E.good_hypotheses ∧ E.ring = ι.range ∧ ∀ l n, w ((E.f l).coeff n) ≤ 1 := by
  obtain ⟨-, add_order_eq_n, hr_intro⟩ := hA
  obtain ⟨⟨hμ, h_mu_property, h_nat_degree_bound_3⟩, hO, hB, h_deformation, -⟩ := hB
  have height_with_iff := cells.height_with_iff
  have ordered_pair : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
    ext a
    exact (hO a).trans (valuation_le_one_iff_maximal_ideal w a)
  have : IsDiscreteValuationRing O := ordered_pair ▸ inferInstance
  have : IsFractionRing O F := ordered_pair ▸ inferInstance
  have order_nonpos : ∀ f ∈ ι.range, f.order ≤ 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
    rw [(h_mu_property a).1]
    exact add_order_eq_n a.1 a.2
  have h_encard_order_eq : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
    rw [← hr_intro]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
      rwa [(h_mu_property _).1] at this
    · intro h f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(h_mu_property a).1]
      exact h a.1 a.2
  obtain ⟨C', orbit_separation_bound, -, h_bound_4⟩ := (height_with_iff.h_order_valuation F g ι.range).1 order_nonpos h_encard_order_eq
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  have iota_sum_eq_j_pow : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, smul_eq_algebraMap_mul]
  have coeff_valuation_bound : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
  have monic_preserved : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, leading_term_at_k j y ∧
      bounded_support_step (algebraMap O F).range y := by
    intro j hj
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := h_nat_degree_bound_3 j hj
    have hfR : f ∈ ι.range := by
      clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact AlgHom.mem_range_self _ _
      | zero => exact Subalgebra.zero_mem _
      | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy => exact subalgebra_closed_under_smul_from_base _ c hy
    refine ⟨f, h_bound_4 ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
      fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
    rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
  have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
    intro x
    have hx : x ∈ Submodule.span F (B : Set A) := h_deformation ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using coeff_valuation_bound y n hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha0, imaginary_part_inequality, ha⟩ := hy
      obtain ⟨c, hc0, hc1, hc⟩ := hz
      refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
      · rw [map_mul]
        exact hm1 _ _ imaginary_part_inequality (by positivity) hc1
      · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
          simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
          ring
        rw [he]
        refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
        · exact hm1 _ _ hc1 (by positivity) (ha n)
        · exact hm1 _ _ imaginary_part_inequality (by positivity) (hc n)
    | smul c y _ hy =>
      obtain ⟨a, ha0, imaginary_part_inequality, ha⟩ := hy
      by_cases hc : w c ≤ 1
      · refine ⟨a, ha0, imaginary_part_inequality, fun n => ?_⟩
        have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
          simp only [iota_sum_eq_j_pow, HahnSeries.coeff_smul, smul_eq_mul]
          ring
        rw [he, map_mul]
        exact hm1 _ _ hc (by positivity) (ha n)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
        · rw [map_mul, map_inv₀]
          exact hm1 _ _ imaginary_part_inequality (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
        · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
            simp only [iota_sum_eq_j_pow, HahnSeries.coeff_smul, smul_eq_mul]
            field_simp
          rw [he]
          exact ha n
  have homogeneous_scaling_identity : ∀ h < 2 * g, ∃ a ≠ (0 : F),
      bounded_support_step (algebraMap O F).range (a • C'.f h) := by
    intro h _
    have hmem : C'.f h ∈ ι.range := h_bound_4 ▸ Algebra.subset_adjoin ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
    obtain ⟨a, ha0, -, ha⟩ := hint x
    exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
  obtain ⟨D, h_etale_chart_2, coproduct_pair_prop, -⟩ := cells.model O F g C' hg orbit_separation_bound monic_preserved homogeneous_scaling_identity
  have h_eval := (height_with_iff.ring_span_char O g D h_etale_chart_2).2.2.2.2.2.1 F (algebraMap O F)
  refine ⟨D.map (algebraMap O F), h_eval.1, coproduct_pair_prop.trans h_bound_4, fun l n => ?_⟩
  change w (((D.f l).map (algebraMap O F)).coeff n) ≤ 1
  rw [HahnSeries.map_coeff]
  exact (hO _).1 ((D.f l).coeff n).2

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data.integral_basis_valuation
