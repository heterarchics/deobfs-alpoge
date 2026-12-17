module
public import Proofs.dual_valuation_props
public import Proofs.height_one_spectrum_lift
public import Proofs.compatible_ring_factorization
public import Proofs.smooth_frame_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open NumberField IsDedekindDomain Module smooth_frame_approximation_height_bounds
open scoped NNReal ENNReal

namespace dual_valuation_height_one_kaehler

theorem valuation_lt_one_iff_inverse_gt_one_dual_valuation_height_one_kaehler {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem valuation_lt_one_at_height_one_spectrum {s : ultrametric_data} {L : Type} [Field L] [NumberField L] {a : L →+* dual_algebraic_closure_Q}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.good_bound_structure_ackermann_iterate_bounds_3 a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_lt_one_iff_inverse_gt_one_dual_valuation_height_one_kaehler _ ((map_ne_zero a).2 hc), valuation_lt_one_iff_inverse_gt_one_dual_valuation_height_one_kaehler _ hc, ← map_inv₀, hw]

theorem compatible_height_one_primes_in_number_field_extension {s : ultrametric_data} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* dual_algebraic_closure_Q} {a' : L' →+* dual_algebraic_closure_Q} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.good_bound_structure_ackermann_iterate_bounds_3 a w) (hw' : s.good_bound_structure_ackermann_iterate_bounds_3 a' w') :
    compatible_valuations w w' := fun c => by
  rw [← valuation_lt_one_at_height_one_spectrum hw', ← valuation_lt_one_at_height_one_spectrum hw, ← RingHom.comp_apply, hb]

theorem existence_of_valuation_bound_from_supremum {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g n : ℕ} {s : ultrametric_data} {φ : F} {x : Fin g → F}
    {r : ℝ≥0} (hn : 0 < n) (h : 1 < (r : ℝ≥0∞) * dual_supremum_level s φ x ^ n) :
    ∃ (v : Valuation F ℝ≥0) (t : ℝ≥0), dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t ∧ 1 < r * t ^ n := by
  unfold dual_supremum_level at h
  simp only [ENNReal.iSup_pow_of_ne_zero hn.ne', ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨v, t, hvt, h⟩ := h
  exact ⟨v, t, hvt, by exact_mod_cast h⟩

theorem kaehler_differential_spanning_dual_valuation_height_one_kaehler {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : smooth_frame_structure w O T) (f : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hc.smooth.1 f with hf | hf
  · obtain ⟨a, -, ha⟩ := hc.span f hf
    exact ⟨a, ha⟩
  rcases eq_or_ne f 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨a, -, ha⟩ := hc.span f⁻¹ hf
  refine ⟨fun i => -(f ^ 2) * a i, ?_⟩
  have h1 := (KaehlerDifferential.D L K).leibniz f f⁻¹
  rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero] at h1
  have h2 : f • (f • KaehlerDifferential.D L K f⁻¹ + f⁻¹ • KaehlerDifferential.D L K f) = 0 := by
    rw [← h1, smul_zero]
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h0, one_smul] at h2
  have key : KaehlerDifferential.D L K f = -(f ^ 2) • KaehlerDifferential.D L K f⁻¹ := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, sq]
    exact h2
  rw [key, ha, Finset.smul_sum]
  simp only [smul_smul]

theorem exists_finitely_supported_action (hB : dual_kaehler_jacobian_transcendence) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : smooth_frame_structure w O T) (φ : K)
    (x : Fin g → K) : ∃ e, eval_2 L φ x = eval_2 L e T := by
  choose A hA using fun i => kaehler_differential_spanning_dual_valuation_height_one_kaehler hc (x i)
  exact ⟨φ * (Matrix.of A).det, (hB L K g T).1 φ x (Matrix.of A) fun i => by simpa using hA i⟩

theorem injectivity_of_on_algebraically_independent_tuple (hB : dual_kaehler_jacobian_transcendence) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    {T : Fin g → F} (hT : AlgebraicIndependent L T) {e e' : F} (h : eval_2 L e T = eval_2 L e' T) : e = e' := by
  have h0 := ((hB L F g T).2.1).1 hT
  have h1 : (e - e') • eval_2 L 1 T = 0 := by
    unfold eval_2 at h ⊢
    rw [one_smul, sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0)

theorem alg_hom_congruence (hM : dual_wronskian_transfer_dual_space_heights_3) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L'] [Field F']
    [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F')
    (hψ : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {g : ℕ} {φ e : F} {x T : Fin g → F}
    (h : eval_2 L φ x = eval_2 L e T) : eval_2 L' (ψ φ) (ψ ∘ x) = eval_2 L' (ψ e) (ψ ∘ T) := by
  have h1 := (hM L F L' F' a ψ g 2 ![φ, -e] ![x, T] hψ).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [h]
    unfold eval_2
    rw [neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  unfold eval_2 at h1 ⊢
  rw [neg_smul, add_neg_eq_zero] at h1
  exact h1

theorem det_of_subfield_matrix {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (O : Subalgebra (𝓞 L) K)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  let M' : Matrix (Fin g) (Fin g) O := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (algebraMap O K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2

theorem membership_in_subalgebra_via (hB : dual_kaehler_jacobian_transcendence) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {g : ℕ} {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : smooth_frame_structure w O T) {e : K}
    (h : differential_form_generated_by L (O : Set K) (eval_2 L e T)) : e ∈ O := by
  obtain ⟨N, a, f, hmem, hω⟩ := h
  choose B h_exists_8 hB' using fun j i => hc.span (f j i) ((hmem j).2 i)
  have hj : ∀ j, eval_2 L (a j) (f j) = eval_2 L (a j * (Matrix.of (B j)).det) T := fun j =>
    (hB L K g T).1 (a j) (f j) (Matrix.of (B j)) fun i => by simpa using hB' j i
  have hsum : eval_2 L e T = eval_2 L (∑ j, a j * (Matrix.of (B j)).det) T := by
    rw [hω]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    unfold eval_2
    rw [Finset.sum_smul]
  rw [injectivity_of_on_algebraically_independent_tuple hB hc.indep hsum]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hmem j).1
    (det_of_subfield_matrix O _ fun i k => by simpa using h_exists_8 j i k)

end dual_valuation_height_one_kaehler

open dual_valuation_height_one_kaehler height_one_spectrum_transfer.height_one_spectrum_transfer_2 in
public theorem main_result_dual_space_heights_2 : dual_prop_m_dual_space_heights_3 := by
  intro hB hM hC hD L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m s w n d theta_series_eq hlt hn
  obtain ⟨v, t, hvt, h1⟩ := existence_of_valuation_bound_from_supremum hn hlt
  obtain ⟨T, term_kshaad, hch, h_exists, hch_t⟩ := ((hC F s v g).2 _ t hvt).1
  obtain ⟨L₂, K₂, _, _, _, _, _, b, a', ψ₂, w₂, O, T₂, _, hcomp, hab, h_psi2_exists, hψ₂, h_bound_70, eventually_near_zero, hT, -, hO⟩ :=
    hD L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g s v T term_kshaad hch
  letI : Algebra L L₂ := b.toAlgebra
  have hw₂ : compatible_valuations w w₂ := compatible_height_one_primes_in_number_field_extension hab theta_series_eq h_bound_70
  obtain ⟨e, he⟩ := exists_finitely_supported_action hB eventually_near_zero (algebraMap K K₂ (m.coeff : K))
    fun j => algebraMap K K₂ (m.coord j : K)
  have heF : ψ₂ e = term_kshaad := by
    have h := alg_hom_congruence hM a' ψ₂ h_psi2_exists.1 he
    have hx : ψ₂ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => ψ (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hψ₂ _
    rw [hx, hT, show ψ₂ (algebraMap K K₂ (m.coeff : K)) = ψ m.coeff from RingHom.congr_fun hψ₂ _, h_exists] at h
    exact (injectivity_of_on_algebraically_independent_tuple hB hch.frame.basis.1 h).symm
  have hb : ∀ z : L₂, ψ₂ (algebraMap L₂ K₂ z) = algebraMap dual_algebraic_closure_Q F (a' z) := fun z =>
    RingHom.congr_fun h_psi2_exists.1 z
  have matrix_det_norm_lower_bound : a' (b d) = a d := RingHom.congr_fun hab d
  have hvy : 1 < v (ψ₂ (algebraMap L₂ K₂ (b d) * e ^ n)) := by
    simp only [map_mul, map_pow, hb, hch.place.const, heF, hch_t, matrix_det_norm_lower_bound]
    exact h1
  have hy0 : algebraMap L₂ K₂ (b d) * e ^ n ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hvy
    exact absurd hvy (not_lt.2 zero_le_one)
  have h_key_input : (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ O := by
    rw [hO, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hvy.le
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := height_one_spectrum_factorization_compatible_valuations_height_one_2 L L₂ w w₂ hw₂
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L'' K'' _ _ _ _ _ b' h_field_elem j hj w'' c hc h_covering_5
  have h_j_eq_comp : j = b'.comp a₁ := RingHom.ext fun z =>
    (algebraMap L'' K'').injective (RingHom.congr_fun (hj.trans h_field_elem.1) z)
  subst h_j_eq_comp
  obtain ⟨β, hβ, h_beta_w_in_lattice⟩ := hL₁ L'' b' w'' h_covering_5
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  obtain ⟨κ, hκ, h_obtained_20⟩ := height_bound_base_change.derivation_induces_residue_derivation β (algebraMap L'' K'') (algebraMap K K'') hcomp
    (by rw [hβ]; exact h_field_elem)
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₂ L'')
  letI : Algebra L₂ L'' := β.toAlgebra
  letI : Algebra K₂ K'' := κ.toAlgebra
  obtain ⟨h_val_subring_2, h_second_3, h_frame_approx⟩ := main_result_instance_smooth_frame_approximation_height_bounds L₂ K₂ g w₂ O T₂ eventually_near_zero L'' K'' w'' h_obtained_20 h_beta_w_in_lattice
  have h_kahler_gen : m.canonical_kahler_generator L'' K'' = eval_2 L'' (κ e) (algebraMap K₂ K'' ∘ T₂) := by
    have h := alg_hom_congruence hM β κ h_obtained_20.1 he
    have hx : κ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => algebraMap K K'' (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hκ _
    rw [hx, show κ (algebraMap K K₂ (m.coeff : K)) = algebraMap K K'' (m.coeff : K) from
      RingHom.congr_fun hκ _] at h
    exact h
  have hreg : differential_form_generated_by L'' (h_val_subring_2 : Set K'')
      (eval_2 L'' (algebraMap L'' K'' c * κ e) (algebraMap K₂ K'' ∘ T₂)) := by
    have h := hc h_val_subring_2 h_second_3.smooth fun r => (h_second_3.above _).2 (w''.valuation_le_one (K := L'') r)
    rw [h_kahler_gen] at h
    unfold eval_2 at h ⊢
    rwa [smul_smul] at h
  have hce : algebraMap L'' K'' c * κ e ∈ h_val_subring_2 := membership_in_subalgebra_via hB h_second_3 hreg
  have h_kappa_mem : κ (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ h_val_subring_2 := h_frame_approx _ h_key_input
  have kappa_algebra_map_eq : κ (algebraMap L₂ K₂ (b d)) = algebraMap L'' K'' ((b'.comp a₁) d) := by
    rw [← RingHom.congr_fun hβ d]
    exact RingHom.congr_fun h_obtained_20.1 (b d)
  have map_ne_zero_proof : κ (algebraMap L₂ K₂ (b d) * e ^ n) ≠ 0 := (map_ne_zero κ).2 hy0
  rw [map_mul, map_pow, kappa_algebra_map_eq] at map_ne_zero_proof
  have moller_character_formula : (b'.comp a₁) d ≠ 0 := fun h0 => map_ne_zero_proof (by rw [h0, map_zero, zero_mul])
  have he0 : κ e ≠ 0 := fun h0 => map_ne_zero_proof (by rw [h0, zero_pow hn.ne', mul_zero])
  have hmem : algebraMap L'' K'' (c ^ n / (b'.comp a₁) d) ∈ h_val_subring_2 := by
    have h := h_val_subring_2.mul_mem (h_val_subring_2.pow_mem hce n) h_kappa_mem
    rw [map_inv₀, map_mul, map_pow, kappa_algebra_map_eq] at h
    convert h using 1
    rw [map_div₀, map_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (pow_ne_zero n he0), mul_one]
  rw [h_second_3.above, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 moller_character_formula))] at hmem
  exact hmem

end bounded_height_framework_2.gaussian_theta_transformations.Dual
