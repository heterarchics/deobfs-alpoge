module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open smooth_frame_approximation_height_bounds _root_.bounded_height_framework_2.gaussian_theta_transformations.Dual valuation_independence_main_theorems NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

namespace gauss_valuation_descent

theorem derivation_bound_from_kahler_span {K N : Type} [Field K] [Field N] [Algebra K N] [Algebra N ℂ] [Algebra K ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (D : Derivation K ℂ ℂ) {β : ℝ≥0} {g : ℕ} (t : Fin g → N)
    (y : N) (a : Fin g → N) (ha : ∀ i, w (algebraMap N ℂ (a i)) ≤ 1)
    (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β)
    (hD : KaehlerDifferential.D K N y = ∑ i, a i • KaehlerDifferential.D K N (t i)) :
    w (D (algebraMap N ℂ y)) ≤ β := by
  have key := congrArg (D.compAlgebraMap N).liftKaehlerDifferential hD
  simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul,
    Derivation.compAlgebraMap_apply] at key
  rw [key]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← one_mul β]
  exact mul_le_mul' (ha i) (hβ i)

theorem finite_dim_of_intermediate_field_containing_image {K E N : Type} [Field K] [Field E] [Field N] [Algebra K N] [Algebra E N]
    [FiniteDimensional E N] (F : IntermediateField K N) (h : ∀ z, algebraMap E N z ∈ F) : FiniteDimensional F N := by
  let : Algebra E F := ((algebraMap E N).codRestrict F h).toAlgebra
  have : IsScalarTower E F N := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite E F N

theorem gen_sub_iterate {E N : Type} [Field E] [Field N] [Algebra E N] [Algebra N ℂ] [Algebra E ℂ]
    [IsScalarTower E N ℂ] (w : Valuation ℂ ℝ≥0) (x : N) (q : ℂ[X])
    (hq : ∀ i, q.coeff i ∈ Set.range (algebraMap E ℂ) ∧ w (q.coeff i) ≤ 1)
    (h₀ : w (q.eval (algebraMap N ℂ x)) < 1) (h₁ : w (q.derivative.eval (algebraMap N ℂ x)) = 1) :
    ∃ p : E[X], (∀ i, w (algebraMap N ℂ (algebraMap E N (p.coeff i))) ≤ 1) ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).eval x)) < 1 ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).derivative.eval x)) = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : E[X], p.map (algebraMap E ℂ) = q := (lifts_iff_coeff_lifts q).2 fun i => (hq i).1
  have ev : ∀ r : E[X], algebraMap N ℂ ((r.map (algebraMap E N)).eval x) = (r.map (algebraMap E ℂ)).eval
      (algebraMap N ℂ x) := fun r => by
    rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply]
  refine ⟨p, fun i => ?_, by rwa [ev], by rwa [derivative_map, ev, ← derivative_map]⟩
  have := (hq i).2
  rwa [coeff_map, IsScalarTower.algebraMap_apply E N ℂ] at this

theorem valuation_lt_one_iff_weight_pos {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x < 1 ↔ v x < 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).lt_iff_lt (x := x) (y := 1)).symm

theorem valuation_one_iff_order_zero {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x = 1 ↔ v x = 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).eq_iff (r := x) (s := 1)).symm

variable [Algebra dual_algebraic_closure_Q ℂ] {K : intermediate_field_Q_abelian_variety_classification} {J : Type} {s : ultrametric_data} {w : Valuation ℂ ℝ≥0} {T : J → ℂ}

theorem aeval_in_filtered_ring_exact_weight (hG : valuation_formula_valuation_extension_main_theorems s w T) (P : MvPolynomial J K) : w (MvPolynomial.aeval T P) =
    (P.map (algebraMap K dual_algebraic_closure_Q)).support.sup fun d => s.v ((P.map (algebraMap K dual_algebraic_closure_Q)).coeff d) := by
  rw [← hG, MvPolynomial.aeval_map_algebraMap]

theorem aeval_valuation_le_one_iff_coefficients (hG : valuation_formula_valuation_extension_main_theorems s w T) (P : MvPolynomial J K) :
    w (MvPolynomial.aeval T P) ≤ 1 ↔ ∀ d, s.v (algebraMap K dual_algebraic_closure_Q (P.coeff d)) ≤ 1 := by
  rw [aeval_in_filtered_ring_exact_weight hG, Finset.sup_le_iff]
  refine ⟨fun h d => ?_, fun h d _ => ?_⟩
  · by_cases hd : d ∈ (P.map (algebraMap K dual_algebraic_closure_Q)).support
    · simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_map] at hd
      simp [hd]
  · rw [MvPolynomial.coeff_map]
    exact h d

theorem aeval_surjective (hG : valuation_formula_valuation_extension_main_theorems s w T) (P : MvPolynomial J K) :
    ∃ c : K, w (MvPolynomial.aeval T P) = s.v (algebraMap K dual_algebraic_closure_Q c) := by
  rw [aeval_in_filtered_ring_exact_weight hG]
  rcases (P.map (algebraMap K dual_algebraic_closure_Q)).support.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h fun d => s.v ((P.map (algebraMap K dual_algebraic_closure_Q)).coeff d)
    exact ⟨P.coeff d, by rw [hd, MvPolynomial.coeff_map]⟩

theorem adjoin_element_valuation_is_base_valuation (hG : valuation_formula_valuation_extension_main_theorems s w T) {z : ℂ} (hz : z ∈ adjoin K (Set.range T)) :
    ∃ c : K, w z = s.v (algebraMap K dual_algebraic_closure_Q c) := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_range_iff (F := K) (i := T) (x := z)).1 hz
  obtain ⟨c₁, h₁⟩ := aeval_surjective hG r
  obtain ⟨c₂, h₂⟩ := aeval_surjective hG q
  exact ⟨c₁ / c₂, by rw [map_div₀, h₁, h₂, map_div₀, map_div₀]⟩

theorem aeval_valuation_le_one_reindex (hG : valuation_formula_valuation_extension_main_theorems s w T) {g : ℕ} (e : J ≃ Fin g) (P : MvPolynomial (Fin g) K) :
    w (MvPolynomial.aeval (T ∘ e.symm) P) ≤ 1 ↔ ∀ d, s.v (algebraMap K dual_algebraic_closure_Q (P.coeff d)) ≤ 1 := by
  rw [← MvPolynomial.aeval_rename, aeval_valuation_le_one_iff_coefficients hG]
  refine ⟨fun h d => ?_, fun h d => ?_⟩
  · simpa [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective] using h (d.mapDomain e.symm)
  · have hd : d = (d.mapDomain e).mapDomain e.symm := by
      rw [← Finsupp.mapDomain_comp, e.symm_comp_self, Finsupp.mapDomain_id]
    rw [hd, MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
    exact h _


theorem dual_algebraic_independent (hT : AlgebraicIndependent dual_algebraic_closure_Q T) {g : ℕ} (e : J ≃ Fin g) :
    AlgebraicIndependent K (T ∘ e.symm) :=
  (hT.comp _ e.symm.injective).restrictScalars (algebraMap K dual_algebraic_closure_Q).injective

theorem intermediate_field_scalar_tower_gauss_valuation_descent {K : intermediate_field_Q_abelian_variety_classification} {E' : IntermediateField K ℂ} (N : IntermediateField E' ℂ) :
    IsScalarTower K N ℂ :=
  .of_algebraMap_eq fun _ => rfl

theorem derivation_bound_main (k : verification_structure_A) {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {N : Type} [Field N] [Algebra K N] [Algebra N ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (wK : HeightOneSpectrum (𝓞 K)) (O : ValuationSubring N)
    (hO : ∀ x, x ∈ O ↔ w (algebraMap N ℂ x) ≤ 1) {g : ℕ} (t : Fin g → N) (hind : AlgebraicIndependent K t)
    (hfin : FiniteDimensional (adjoin K (Set.range t)) N) (height_one_integral_cond : height_one_spectrum_integral_condition wK t O)
    (complex_sign_to_zmod2 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c))
    (hres : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ adjoin K (Set.range t)) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1)
    (D : Derivation dual_algebraic_closure_Q ℂ ℂ) {β : ℝ≥0} (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β) (y : N)
    (hy : w (algebraMap N ℂ y) ≤ 1) : w (D (algebraMap N ℂ y)) ≤ β := by
  obtain ⟨O', h_comap_bound, eventually_near_zero⟩ := k.valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3 K N g wK O t hind hfin height_one_integral_cond complex_sign_to_zmod2 hres
  have mem : ∀ x, x ∈ O' ↔ w (algebraMap N ℂ x) ≤ 1 := fun x => by
    rw [← SetLike.mem_coe, h_comap_bound, SetLike.mem_coe, hO]
  obtain ⟨a, ha, hD⟩ := eventually_near_zero.span y ((mem y).2 hy)
  exact derivation_bound_from_kahler_span w (D.restrictScalars K) t y a (fun i => (mem _).1 (ha i)) hβ hD

end gauss_valuation_descent

open gauss_valuation_descent in
theorem valuation_implication_chain_valuation_extension_main_theorems : verification_structure_A → valuation_algebraic_independence_characterization → derivation_valuation_bound_valuation_extension_main_theorems := by
  intro k gp _ K _ J _ s w T E M hG hE h_e_le_m hM D β hβ y is_step_fn hy
  subst hE
  have all_evals_vanish := (gp s J).2 w T hG
  obtain ⟨g, ⟨e⟩⟩ : ∃ g, Nonempty (J ≃ Fin g) := ⟨Nat.card J, ⟨Finite.equivFin J⟩⟩
  let E' : IntermediateField K ℂ := adjoin K (Set.range T)
  have h_y_witness_2 : IsIntegral E' y := (hM y is_step_fn).1.isIntegral
  let N : IntermediateField E' ℂ := E'⟮y⟯
  have : FiniteDimensional E' N := adjoin.finiteDimensional h_y_witness_2
  have := intermediate_field_scalar_tower_gauss_valuation_descent N
  let f : N →ₐ[K] ℂ := IsScalarTower.toAlgHom K N ℂ
  obtain ⟨wK, hwK⟩ := (k.dual_number_field_splitting_statement K (algebraMap K dual_algebraic_closure_Q)).2.1 s
  let fin_to_adjoin : Fin g → N := fun i => algebraMap E' N ⟨T (e.symm i), subset_adjoin K _ ⟨_, rfl⟩⟩
  have h_degree_le_n : ∀ i, algebraMap N ℂ (fin_to_adjoin i) = T (e.symm i) := fun i => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have h_exists_28 : (fun i => f (fin_to_adjoin i)) = T ∘ e.symm := funext h_degree_le_n
  let F : IntermediateField K N := adjoin K (Set.range fin_to_adjoin)
  have isderm_implies_vanishing : ∀ z : E', algebraMap E' N z ∈ F := by
    intro z
    have hle : E' ≤ F.map f := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨fin_to_adjoin (e j), subset_adjoin K _ ⟨e j, rfl⟩, congrArg T (e.symm_apply_apply j)⟩
    obtain ⟨u, hu, u_ne_zero_3⟩ := hle z.2
    have : u = algebraMap E' N z := Subtype.ext u_ne_zero_3
    exact this ▸ hu
  have hfin : FiniteDimensional F N := finite_dim_of_intermediate_field_containing_image F isderm_implies_vanishing
  let v : Valuation N ℝ≥0 := w.comap (algebraMap N ℂ)
  let O := v.valuationSubring
  have hO : v.IsEquiv O.valuation := Valuation.isEquiv_valuation_valuationSubring v
  have restricted_triple_subtype : ∀ x : N, (x : ℂ) ∈ M := by
    let M' : IntermediateField E' ℂ := { M with algebraMap_mem' := fun z => h_e_le_m z.2 }
    have hNM : N ≤ M' := adjoin_simple_le_iff.2 is_step_fn
    exact fun x => hNM x.2
  have valuation_of_N_is_trivial : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := (hM _ (restricted_triple_subtype x)).2.1
    obtain ⟨c, hc⟩ := adjoin_element_valuation_is_base_valuation hG hz
    refine ⟨c, hO.eq_iff.1 ?_⟩
    change w (x : ℂ) = w (algebraMap K ℂ c)
    rw [hxz, hc, ← all_evals_vanish.2.1]
    rfl
  have teichmuller_rep_additive_map : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ F) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hq, hq₀, hq₁⟩ := (hM _ (restricted_triple_subtype x)).2.2 ((Valuation.mem_valuationSubring_iff v x).1 hx)
    obtain ⟨p, hp, hp₀, hp₁⟩ := gen_sub_iterate (E := E') w x q (fun i => ⟨⟨⟨_, (hq i).1⟩, rfl⟩, (hq i).2⟩) hq₀ hq₁
    refine ⟨p.map (algebraMap E' N), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [coeff_map]
      exact (Valuation.mem_valuationSubring_iff v _).2 (hp i)
    · rw [coeff_map]
      exact isderm_implies_vanishing _
    · exact (valuation_lt_one_iff_weight_pos v _).2 hp₀
    · exact (valuation_one_iff_order_zero v _).2 hp₁
  have spectrum_integral : height_one_spectrum_integral_condition wK fin_to_adjoin O := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    change w (f (MvPolynomial.aeval fin_to_adjoin P)) ≤ 1 ↔ _
    rw [MvPolynomial.comp_aeval_apply, h_exists_28, aeval_valuation_le_one_reindex hG e]
    exact forall_congr' fun d => hwK _
  have hind : AlgebraicIndependent K fin_to_adjoin := by
    have h_f_exists_3 : ⇑f ∘ fin_to_adjoin = T ∘ e.symm := h_exists_28
    exact AlgebraicIndependent.of_comp f (h_f_exists_3 ▸ dual_algebraic_independent all_evals_vanish.1 e)
  have h_16 : algebraMap N ℂ ⟨y, mem_adjoin_simple_self E' y⟩ = y := rfl
  have := derivation_bound_main k w wK O (fun x => Valuation.mem_valuationSubring_iff v x) fin_to_adjoin hind hfin spectrum_integral valuation_of_N_is_trivial teichmuller_rep_additive_map D
    (fun i => (h_degree_le_n i).symm ▸ hβ (e.symm i)) ⟨y, mem_adjoin_simple_self E' y⟩ (h_16.symm ▸ hy)
  rwa [h_16] at this

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
