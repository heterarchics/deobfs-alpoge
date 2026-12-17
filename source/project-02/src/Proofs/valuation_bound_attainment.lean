import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

namespace height_pair_extraction

open Module reduced_basis_valuation integral_element_structure
open scoped NNReal Classical

variable {L Ω K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem valuation_bound_propagation_valuation_bound_attainment (V : ValuationSubring K) (G : Finset W) (f : W →ₗ[K] K) {a : V.ValueGroup}
    (h : ∀ g ∈ G, V.valuation (f g) ≤ a) {w : W} (hw : w ∈ energy_vector G V) : V.valuation (f w) ≤ a := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    have : c • y = (c : K) • y := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hy

theorem fin_last_characterization {r : ℕ} {j : Fin (r + 2)} (hj : (Fin.last r).castSucc < j) : j = Fin.last (r + 1) := by
  have := j.isLt
  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hj
  exact Fin.ext (by rw [Fin.val_last]; omega)

def reindexed_matrix_det {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g : W) : W →ₗ[K] K :=
  e.repr g (Fin.last r).castSucc • e.coord (Fin.last (r + 1)) -
    e.repr g (Fin.last (r + 1)) • e.coord (Fin.last r).castSucc

theorem cross_product_linear_form_evaluation {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g h : W) :
    reindexed_matrix_det e g h = e.repr g (Fin.last r).castSucc * e.repr h (Fin.last (r + 1)) -
      e.repr g (Fin.last (r + 1)) * e.repr h (Fin.last r).castSucc := by
  simp [reindexed_matrix_det]

variable [IsAlgClosed K] {r : ℕ} {G : Finset W} {e : Basis (Fin (r + 2)) K W} {M : Fin (r + 2) → lattice_integral_closure K}

theorem valuation_attainment_at_last_coordinate (hS : polynomial_conditions_structure L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ weight_function_sieve_bilinear_intersection_axioms (M (Fin.last _)) V) ∧
      ∃ g ∈ G, V.valuation (e.repr g (Fin.last _)) = weight_function_sieve_bilinear_intersection_axioms (M (Fin.last _)) V := by
  obtain ⟨u, hu⟩ := divisor_equiv_exists (M (Fin.last _)) V
  have hu0 := divisor_equiv_nonzero hu
  rw [← divisor_equiv_iff_valuation_eq.mp hu]
  have hle : ∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ V.valuation u := fun g hg =>
    (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hu0).2 (hS.2 V hV _ u _ hu ⟨g, Submodule.subset_span hg,
      fun j hj => absurd hj (not_lt.2 (Fin.le_last j)), rfl⟩)
  refine ⟨hle, ?_⟩
  obtain ⟨w, hw, -, hwu⟩ := hS.1 V hV _ u hu
  rcases G.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exfalso
    have : w = 0 := by simpa [energy_vector] using hw
    exact hu0 (by simp [← hwu, this])
  obtain ⟨g, hg, hmax⟩ := G.exists_max_image (fun g => V.valuation (e.repr g (Fin.last _))) kernel_nonzero
  refine ⟨g, hg, le_antisymm (hle g hg) ?_⟩
  have := valuation_bound_propagation_valuation_bound_attainment V G (e.coord (Fin.last _)) (a := V.valuation (e.repr g (Fin.last _)))
    (fun g' hg' => by simpa using hmax g' hg') hw
  simpa [hwu] using this

theorem valuation_attainment_on_span (hS : polynomial_conditions_structure L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ w ∈ energy_vector G V, e.repr w (Fin.last _) = 0 →
      V.valuation (e.repr w (Fin.last r).castSucc) ≤ weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V) ∧
    ∃ w ∈ energy_vector G V, e.repr w (Fin.last _) = 0 ∧
      V.valuation (e.repr w (Fin.last r).castSucc) = weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V := by
  obtain ⟨u, hu⟩ := divisor_equiv_exists (M (Fin.last r).castSucc) V
  rw [← divisor_equiv_iff_valuation_eq.mp hu]
  obtain ⟨w, hw, hz, hwu⟩ := hS.1 V hV _ u hu
  refine ⟨fun w' hw' h0 => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (divisor_equiv_nonzero hu)).2 (hS.2 V hV _ u _ hu ⟨w', hw', fun j hj => ?_, rfl⟩),
    w, hw, hz _ (Fin.castSucc_lt_last _), by rw [hwu]⟩
  rw [fin_last_characterization hj]
  exact h0

theorem valuation_bound_attainment (hS : polynomial_conditions_structure L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, ∀ h ∈ G, V.valuation (reindexed_matrix_det e g h) ≤
      weight_function_sieve_bilinear_intersection_axioms (M (Fin.last _)) V * weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V) ∧
    ∃ g ∈ G, ∃ h ∈ G, V.valuation (reindexed_matrix_det e g h) =
      weight_function_sieve_bilinear_intersection_axioms (M (Fin.last _)) V * weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V := by
  obtain ⟨hle, g₁, hg₁, h₁⟩ := valuation_attainment_at_last_coordinate hS hV
  obtain ⟨hle', w₀, hw₀, hl₀, h₀⟩ := valuation_attainment_on_span hS hV
  set a := e.repr g₁ (Fin.last (r + 1)) with a_norm_sq
  have ha : a ≠ 0 := fun h => divisor_valuation_ne_zero (M _) V (by rw [← h₁, h, map_zero])
  have red : ∀ g ∈ G, ∃ α ∈ V, V.valuation (e.repr g (Fin.last r).castSucc -
      α * e.repr g₁ (Fin.last r).castSucc) ≤ weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V ∧
      e.repr g (Fin.last (r + 1)) = α * a := by
    intro g hg
    have hα : e.repr g (Fin.last (r + 1)) / a ∈ V := (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V ha).1 (h₁ ▸ hle g hg)
    refine ⟨_, hα, ?_, by field_simp⟩
    have hmem : g - (e.repr g (Fin.last (r + 1)) / a) • g₁ ∈ energy_vector G V :=
      Submodule.sub_mem _ (Submodule.subset_span hg) (valuation_ring_smul_mem hα (Submodule.subset_span hg₁))
    have h0 : e.repr (g - (e.repr g (Fin.last (r + 1)) / a) • g₁) (Fin.last _) = 0 := by
      simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← a_norm_sq]
      field_simp
      ring
    simpa using hle' _ hmem h0
  have key : ∀ γ ∈ V, ∀ y : K, V.valuation y ≤ weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V →
      V.valuation (γ * a * y) ≤ weight_function_sieve_bilinear_intersection_axioms (M (Fin.last _)) V * weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V := by
    intro γ hγ y hy
    rw [map_mul, map_mul, mul_assoc, h₁]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hγ)).trans (mul_le_mul' le_rfl hy)
  have bound_monotone_exponent : ∀ g ∈ G, ∀ h ∈ G, V.valuation (reindexed_matrix_det e g h) ≤
      weight_function_sieve_bilinear_intersection_axioms (M (Fin.last _)) V * weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V := by
    intro g hg h hh
    obtain ⟨α, hα, hg', hgl⟩ := red g hg
    obtain ⟨β, hβ, hh', h_weighted_sum_eq⟩ := red h hh
    have e1 : reindexed_matrix_det e g h = β * a * (e.repr g (Fin.last r).castSucc - α * e.repr g₁ (Fin.last r).castSucc) -
        α * a * (e.repr h (Fin.last r).castSucc - β * e.repr g₁ (Fin.last r).castSucc) := by
      rw [cross_product_linear_form_evaluation, hgl, h_weighted_sum_eq]; ring
    rw [e1]
    exact (V.valuation.map_sub _ _).trans (max_le (key β hβ _ hg') (key α hα _ hh'))
  refine ⟨bound_monotone_exponent, g₁, hg₁, ?_⟩
  have hw : V.valuation (reindexed_matrix_det e g₁ w₀) = weight_function_sieve_bilinear_intersection_axioms (M (Fin.last _)) V * weight_function_sieve_bilinear_intersection_axioms (M (Fin.last r).castSucc) V := by
    rw [cross_product_linear_form_evaluation, hl₀, mul_zero, zero_sub, Valuation.map_neg, map_mul, ← a_norm_sq, h₁, h₀]
  obtain ⟨h, hh, hmax⟩ := G.exists_mem_eq_sup ⟨g₁, hg₁⟩ fun h => V.valuation (reindexed_matrix_det e g₁ h)
  refine ⟨h, hh, le_antisymm (bound_monotone_exponent g₁ hg₁ h hh) ?_⟩
  rw [← hw, ← hmax]
  exact valuation_bound_propagation_valuation_bound_attainment V G (reindexed_matrix_det e g₁) (fun h' hh' => Finset.le_sup (f := fun h => V.valuation (reindexed_matrix_det e g₁ h)) hh') hw₀

omit [IsAlgClosed K] in
theorem alg_closed_valuation_bound_implies [IsAlgClosed K] {t : Ω} {x : K} {B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ} (hB : bilinear_form_axioms L t x B)
    {ι : Type} [Fintype ι] (s : ι → K) (D : lattice_integral_closure K) (h : ∀ V : ValuationSubring K, Over L Ω V →
      (∀ i, V.valuation (s i) ≤ weight_function_sieve_bilinear_intersection_axioms D V) ∧ ∃ i, V.valuation (s i) = weight_function_sieve_bilinear_intersection_axioms D V) :
    bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B D := by
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := (h ⊤ fun _ => ValuationSubring.mem_top _).2
    exact divisor_valuation_ne_zero D ⊤ (by rw [← hi]; simp)
  have h_c_prime_3 : equivalent_characters L Ω D (mk_word s) := fun V hV => by
    rw [valuation_of_support_divisor hs]
    obtain ⟨hle, i, hi⟩ := h V hV
    exact le_antisymm (hi.symm.le.trans (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)))
      (Finset.sup_le fun j _ => hle j)
  obtain ⟨S, -, hS⟩ := as_finsupp_single hs
  intro E hE
  rw [hB.symm, h_c_prime_3.valuation_eventually_max.right hB E, hS, hB.symm]
  exact hB.effective_hilbert_nullstellensatz_char_zero_reduction_valuation S E hE

end height_pair_extraction

theorem instance_extended_scheme_cofinal_bounds_2 : implication_h_m_to_height_pair := by
  intro _ _ _ L Ω K _ _ _ _ _ t x _ hx B hB W _ _ r G e M hS
  have := hx.closed
  refine ⟨height_pair_extraction.alg_closed_valuation_bound_implies hB (fun g : G => e.repr g.1 (Fin.last _)) _ fun V hV => ?_,
    height_pair_extraction.alg_closed_valuation_bound_implies hB (fun p : G × G => height_pair_extraction.reindexed_matrix_det e p.1.1 p.2.1) _ fun V hV => ?_⟩
  · obtain ⟨hle, g, hg, h⟩ := height_pair_extraction.valuation_attainment_at_last_coordinate hS hV
    exact ⟨fun i => hle i.1 i.2, ⟨g, hg⟩, h⟩
  · obtain ⟨hle, g, hg, h, hh, e1⟩ := height_pair_extraction.valuation_bound_attainment hS hV
    rw [integral_element_structure.S_bound_add_le_shift]
    exact ⟨fun p => hle p.1.1 p.1.2 p.2.1 p.2.2, (⟨g, hg⟩, ⟨h, hh⟩), e1⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
