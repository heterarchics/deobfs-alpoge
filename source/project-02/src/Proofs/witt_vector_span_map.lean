import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical Matrix

namespace witt_vector_valuation_span

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem valuation_subring_smul_coeq {V : ValuationSubring K} (c : V) (w : W) : c • w = (c : K) • w := rfl

theorem map_preserves_span_valuation_power_approximation {V : ValuationSubring K} (f : W →ₗ[K] W') {S : Set W} {T : Set W'}
    (h : ∀ y ∈ S, f y ∈ Submodule.span V T) {y : W} (hy : y ∈ Submodule.span V S) :
    f y ∈ Submodule.span V T := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [valuation_subring_smul_coeq, map_smul]; exact valuation_ring_smul_mem c.2 hy

theorem span_inequality_via_ratio_in_V {V : ValuationSubring K} {α : Type} (d : α → W) {S S' : Set α} (hS : S ⊆ S')
    {a a' : K} (ha' : a' ≠ 0) (h : a / a' ∈ V) :
    Submodule.span V ((fun f => a • d f) '' S) ≤ Submodule.span V ((fun f => a' • d f) '' S') := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have e : a • d f = (a / a') • (a' • d f) := by rw [smul_smul, div_mul_cancel₀ _ ha']
  show a • d f ∈ _
  rw [e]
  exact valuation_ring_smul_mem h (Submodule.subset_span ⟨f, hS hf, rfl⟩)


section Maps

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r n : ℕ}

theorem up_commutes_with_smul (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

theorem up_finite_sum {α : Type} (A : Finset α) (c : α → Ω) (q : α → Fin r → Ω) :
    up K (∑ i ∈ A, c i • q i) = ∑ i ∈ A, algebraMap Ω K (c i) • up K (q i) := by
  ext j
  · simp [up, Finset.sum_apply, Prod.fst_sum, map_sum, Algebra.smul_def]
  · simp [up, Prod.snd_sum]

def scaled_valuation_on_sum_type (π : Matrix (Fin n) (Fin r) Ω) : multiplicative_submultiplicative K r →ₗ[K] multiplicative_submultiplicative K n where
  toFun g := (π.map (algebraMap Ω K) *ᵥ g.1, g.2)
  map_add' g g' := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c g := by ext <;> simp [Matrix.mulVec_smul]

theorem matrix_linear_map_apply_witt_vector_valuation_span (π : Matrix (Fin n) (Fin r) Ω) (g : multiplicative_submultiplicative K r) :
    scaled_valuation_on_sum_type π g = (π.map (algebraMap Ω K) *ᵥ g.1, g.2) := rfl

theorem matrix_linear_map_on_up (π : Matrix (Fin n) (Fin r) Ω) (e : Fin r → Ω) : scaled_valuation_on_sum_type π (up K e) = up K (π *ᵥ e) := by
  ext j
  · simp only [matrix_linear_map_apply_witt_vector_valuation_span, up]
    exact (RingHom.map_mulVec (algebraMap Ω K) π e j).symm
  · rfl

theorem witt_frobenius_twist_component (κ : Fin r → Ω) (g : multiplicative_submultiplicative K r) : (valuation_subring_ring_hom_quadratic_adjoin_valuation κ g).1 = (algebraMap Ω K ∘ κ) ⬝ᵥ g.1 := by
  simp [valuation_subring_ring_hom_quadratic_adjoin_valuation, dotProduct, Algebra.smul_def]

theorem twist_compatibility_with_matrix_map (π : Matrix (Fin n) (Fin r) Ω) {κ : Fin r → Ω} {κ' : Fin n → Ω} (h : κ' ᵥ* π = κ)
    (g : multiplicative_submultiplicative K r) : valuation_subring_ring_hom_quadratic_adjoin_valuation κ' (scaled_valuation_on_sum_type π g) = valuation_subring_ring_hom_quadratic_adjoin_valuation κ g := by
  ext
  · rw [witt_frobenius_twist_component, witt_frobenius_twist_component, matrix_linear_map_apply_witt_vector_valuation_span, Matrix.dotProduct_mulVec, ← h]
    congr 1
    ext l
    exact (RingHom.map_vecMul (algebraMap Ω K) π κ' l).symm
  · rfl

end Maps
section ring_hom_data

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

def sup_det_log_bound (b : ring_hom_data L t) : Ω := if 1 < b.1 t then t else 1

theorem valuation_of_special_element_eq_max (b : ring_hom_data L t) : b.1 (sup_det_log_bound b) = max 1 (b.1 t) := by
  unfold sup_det_log_bound
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · simp [max_eq_left (not_lt.1 h)]

theorem special_element_nonzero (ht : t ≠ 0) (b : ring_hom_data L t) : sup_det_log_bound b ≠ 0 := by
  unfold sup_det_log_bound
  split_ifs <;> simp [ht]

theorem valuation_special_element_in_subring (ht : t ≠ 0) (b : ring_hom_data L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) :
    V.valuation (algebraMap Ω K (sup_det_log_bound b)) = max 1 (V.valuation (algebraMap Ω K t)) := by
  rcases h with h | h
  · have h1 : V.valuation (algebraMap Ω K t) = 1 := by
      have hle := (V.valuation_le_one_iff _).2 (h t)
      have hinv := (V.valuation_le_one_iff _).2 (h t⁻¹)
      rw [map_inv₀, map_inv₀] at hinv
      have kernel_nonzero : V.valuation (algebraMap Ω K t) ≠ 0 := by simp [ht]
      exact le_antisymm hle ((inv_le_one₀ (zero_lt_iff.2 kernel_nonzero)).1 hinv)
    unfold sup_det_log_bound
    split_ifs <;> simp [h1]
  · unfold sup_det_log_bound
    split_ifs with hb
    · have hn : algebraMap Ω K t ∉ V := fun m => (not_le.2 hb) ((h t).1 m)
      rw [← V.valuation_le_one_iff, not_le] at hn
      exact (max_eq_right hn.le).symm
    · have hm := (V.valuation_le_one_iff _).2 ((h t).2 (not_lt.1 hb))
      simp [max_eq_left hm]

theorem tau_satisfies_divisibility_condition (hG : valuation_divisibility_axioms) [IsAlgClosed K] (V : ValuationSubring K) {τ : K}
    (hτ : V.valuation τ = max 1 (V.valuation (algebraMap Ω K t))) : good_element_structure_derivation_valuation_approximation (ef K t) V τ := by
  refine ((hG K V).2.2.2 (Fin 2) ![1, algebraMap Ω K t] τ ?_).2 ?_
  · intro h
    simpa using congrFun h 0
  · rw [hτ]
    simp [Fin.univ_succ]

theorem derivation_power_scaling (hG : valuation_divisibility_axioms) [IsAlgClosed K] (V : ValuationSubring K) {D : lattice_integral_closure K} {u τ : K}
    (hu : good_element_structure_derivation_valuation_approximation D V u) (hτ : good_element_structure_derivation_valuation_approximation (ef K t) V τ) (k : ℕ) : good_element_structure_derivation_valuation_approximation (D + (k : ℚ) • ef K t) V (u * τ ^ k) :=
  (((hG K V).2.1 D u hu).2.2.2 _ _ (((hG K V).2.2.1 _ τ k).1 hτ)).1

theorem derivation_unit_nonzero (hG : valuation_divisibility_axioms) [IsAlgClosed K] (V : ValuationSubring K) {D : lattice_integral_closure K} {u : K}
    (hu : good_element_structure_derivation_valuation_approximation D V u) : u ≠ 0 := ((hG K V).2.1 D u hu).1

theorem ratio_in_valuation_subring_witt_vector_valuation_span (hG : valuation_divisibility_axioms) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : good_element_structure_derivation_valuation_approximation (mk_word s) V u) (i : ι) : s i / u ∈ V := by
  rw [← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (derivation_unit_nonzero hG V hu), ((hG K V).2.2.2 ι s u hs).1 hu]
  exact Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)

theorem exists_nonzero_component_integral (hG : valuation_divisibility_axioms) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : good_element_structure_derivation_valuation_approximation (mk_word s) V u) : ∃ i, s i ≠ 0 ∧ u / s i ∈ V := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    (fun i => V.valuation (s i))
  have frame_derivative_formula := ((hG K V).2.2.2 ι s u hs).1 hu
  rw [hi] at frame_derivative_formula
  have hsi : s i ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at frame_derivative_formula
    exact derivation_unit_nonzero hG V hu frame_derivative_formula
  exact ⟨i, hsi, (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hsi).1 frame_derivative_formula.le⟩

theorem embed_equivariant {ρ : ℕ} {ν : ring_hom_data L t → (Fin ρ → Ω) → ℝ≥0} (h : admissible_norm ν (⊤ : Submodule Ω (Fin ρ → Ω)))
    (b : ring_hom_data L t) (c : Ω) (v : Fin ρ → Ω) : ν b (c • v) = b.1 c * ν b v := by
  obtain ⟨r, e, he, h_witness_3⟩ := h.1 b
  exact h_witness_3.smul c (he ▸ Submodule.mem_top)

end ring_hom_data
section cross_term_type

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem special_element_powers_integral (hG : valuation_divisibility_axioms) [IsAlgClosed K] (ht : t ≠ 0) (b : ring_hom_data L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) (k : ℕ) :
    good_element_structure_derivation_valuation_approximation (ef K t) V (algebraMap Ω K (sup_det_log_bound b)) ∧ (algebraMap Ω K (sup_det_log_bound b) ^ k)⁻¹ ∈ V ∧
      algebraMap Ω K t ^ k / algebraMap Ω K (sup_det_log_bound b) ^ k ∈ V ∧ algebraMap Ω K (sup_det_log_bound b) ≠ 0 := by
  have frame_derivative_formula := valuation_special_element_in_subring ht b V h
  have h0 : algebraMap Ω K (sup_det_log_bound b) ≠ 0 := by simp [special_element_nonzero ht b]
  refine ⟨tau_satisfies_divisibility_condition hG V frame_derivative_formula, ?_, ?_, h0⟩
  · rw [← V.valuation_le_one_iff, map_inv₀, map_pow, frame_derivative_formula]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  · rw [← div_pow]
    exact pow_mem ((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h0).1 (frame_derivative_formula ▸ le_max_right _ _)) k

variable {ρ : ℕ} {ν : ring_hom_data L t → (Fin ρ → Ω) → ℝ≥0}

theorem norm_bound_implies_unit (h : admissible_norm ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : ring_hom_data L t) {k : ℕ} {q : Fin ρ → Ω}
    (hq : ν b q ≤ max 1 (b.1 t) ^ k) : ν b ((sup_det_log_bound b ^ k)⁻¹ • q) ≤ 1 := by
  have hpos : 0 < max 1 (b.1 t) ^ k := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) k
  rw [embed_equivariant h, map_inv₀, map_pow, valuation_of_special_element_eq_max]
  exact (inv_mul_le_iff₀ hpos).2 (by simpa using hq)

theorem unit_norm_scaling_bound (h : admissible_norm ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : ring_hom_data L t) (k : ℕ) {e : Fin ρ → Ω}
    (he : ν b e ≤ 1) : ν b (sup_det_log_bound b ^ k • e) ≤ max 1 (b.1 t) ^ k := by
  rw [embed_equivariant h, map_pow, valuation_of_special_element_eq_max]
  exact mul_le_of_le_one_right (by positivity) he

theorem up_map_scalar_commute (ht : t ≠ 0) (b : ring_hom_data L t) (k : ℕ) (u : K) (q : Fin ρ → Ω) :
    (u * algebraMap Ω K (sup_det_log_bound b) ^ k) • up K ((sup_det_log_bound b ^ k)⁻¹ • q) = u • up K q := by
  have h0 : algebraMap Ω K (sup_det_log_bound b) ^ k ≠ 0 := pow_ne_zero _ (by simp [special_element_nonzero ht b])
  rw [up_commutes_with_smul, smul_smul, map_inv₀, map_pow, mul_assoc, mul_inv_cancel₀ h0, mul_one]

end cross_term_type
section differential_operator_structure

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {n : ℕ}

theorem derivation_on_t_minus_c {x : K} {A A' : Derivation ℤ K K} (hD : derivation_pair_structure L t x A A') (c : L) :
    ratio_pair A A' (algebraMap Ω K (t - algebraMap L Ω c)) = ((algebraMap Ω K (t - algebraMap L Ω c))⁻¹, 0) := by
  have hA : A (algebraMap Ω K (t - algebraMap L Ω c)) = 1 := by
    rw [map_sub, A.map_sub, hD.edge_point, show algebraMap Ω K (algebraMap L Ω c) = card_le_pow_self Ω c from rfl, hD.const,
      sub_zero]
  have hA' : A' (algebraMap Ω K (t - algebraMap L Ω c)) = 0 := hD.vert _
  ext
  · show A _ / _ = _
    rw [hA, one_div]
  · show A' _ / _ = 0
    rw [hA', zero_div]

theorem dot_product_up_map (κ' : Fin n → Ω) (a : K) (q : Fin n → Ω) :
    valuation_subring_ring_hom_quadratic_adjoin_valuation κ' (a • up K q) = (a * algebraMap Ω K (κ' ⬝ᵥ q), 0) := by
  ext
  · rw [witt_frobenius_twist_component, Prod.smul_fst]
    show (algebraMap Ω K ∘ κ') ⬝ᵥ (a • (algebraMap Ω K ∘ q)) = _
    rw [dotProduct_smul, RingHom.map_dotProduct, smul_eq_mul]
  · simp [valuation_subring_ring_hom_quadratic_adjoin_valuation, up]

theorem derivation_scaling_formula {x : K} {A A' : Derivation ℤ K K} (hD : derivation_pair_structure L t x A A') (c : L)
    (h : t - algebraMap L Ω c ≠ 0) {p : Ω} (hp : p ≠ 0) (k : ℕ) (κ' : Fin n → Ω) {u : K} (hu : u ≠ 0)
    (a : K) (q : Fin n → Ω) : valuation_subring_ring_hom_quadratic_adjoin_valuation κ' (a • up K q) = ((a / u) * algebraMap Ω K
      (κ' ⬝ᵥ ((p ^ k)⁻¹ • q) * (t - algebraMap L Ω c))) •
        ((u * algebraMap Ω K p ^ k) • ratio_pair A A' (algebraMap Ω K (t - algebraMap L Ω c))) := by
  have hp' : algebraMap Ω K p ≠ 0 := by simpa using hp
  have h' : algebraMap Ω K (t - algebraMap L Ω c) ≠ 0 := (map_ne_zero _).2 h
  rw [dot_product_up_map, derivation_on_t_minus_c hD c]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, dotProduct_smul, map_mul, map_inv₀, map_pow]
    field_simp
  · simp

end differential_operator_structure
end witt_vector_valuation_span

open witt_vector_valuation_span in
theorem a_h_m_to_t_implication_proof : implication_h_m_to_exponential_projection := by
  intro extended_scheme_structure_instance valuation_extension_property_via_adjoin hG L Ω K _ _ _ _ _ t x hL hx A A' hD r n κ ν P G ι _ s full_reduction_construction admissible_degree_instances hs h_intro_133 π κ' ν' block_sign_matrix hle hκ nonvanishing_log_representation
  have := hx.closed
  have ht : t ≠ 0 := fun h => hL.trans (h ▸ isAlgebraic_zero)
  have htc : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c h =>
    hL.trans (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)
  obtain ⟨k₀, hk⟩ := valuation_extension_property_via_adjoin.module_approximation L Ω t hL (Fin n → Ω) ν' ⊤ block_sign_matrix
  obtain ⟨B, hB⟩ := hk k₀ le_rfl
  obtain ⟨Z, morphism_evaluation_at_points⟩ := nonvanishing_log_representation
  obtain ⟨Ψ, hΨ⟩ := h_intro_133.log
  have hU := fun V : ValuationSubring K => valuation_extension_property_via_adjoin.under L Ω t hL K V
  refine ⟨P.image (π *ᵥ ·), G.image (scaled_valuation_on_sum_type π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • scaled_valuation_on_sum_type π g) ∪
    (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1), k₀, block_sign_matrix, ?_, h_intro_133.flat, ?_⟩
  · intro b V hV
    obtain ⟨u, θ, y, hu, hθ, hy, hyV, p, h_mul_ne_zero, ⟨c, p₀, hp₀, rfl⟩, w, h_deformation⟩ := h_intro_133.shape b V hV
    obtain ⟨last_component_3, hinv, main_approximation_existence_e7_padic_matrix_and_dense_action, g_nonzero_tau⟩ := special_element_powers_integral hG ht b V ((hU V).2 b hV) k₀
    have hu0 := derivation_unit_nonzero hG V hu
    set τ := algebraMap Ω K (sup_det_log_bound b) with hτ
    let ψ : multiplicative_submultiplicative K r →ₗ[K] multiplicative_submultiplicative K n := τ ^ k₀ • scaled_valuation_on_sum_type π
    have hψ : ∀ g, ψ g = τ ^ k₀ • scaled_valuation_on_sum_type π g := fun g => rfl
    set G' := G.image (scaled_valuation_on_sum_type π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • scaled_valuation_on_sum_type π g) ∪
      (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1) with hG'
    have hgen : ∀ g ∈ G, ψ g ∈ (G' : Set (multiplicative_submultiplicative K n)) := by
      intro g hg
      rw [hψ, hτ]
      unfold sup_det_log_bound
      split_ifs
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      · rw [map_one, one_pow, one_smul]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
    have germ_weighted_count : ∀ g ∈ Submodule.span V (G : Set (multiplicative_submultiplicative K r)), ψ g ∈ Submodule.span V (G' : Set (multiplicative_submultiplicative K n)) :=
      fun g hg => map_preserves_span_valuation_power_approximation ψ (fun g hg => Submodule.subset_span (hgen g hg)) hg
    refine ⟨u * τ ^ k₀, θ, y, derivation_power_scaling hG V hu last_component_3 k₀, hθ, hy, hyV, π *ᵥ (c • p₀), (hle b _).trans h_mul_ne_zero,
      ⟨c, π *ᵥ p₀, Finset.mem_image_of_mem _ hp₀, Matrix.mulVec_smul π c p₀⟩,
      τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), ?_⟩
    have e1 : ∀ e, ψ (u • up K e) = (u * τ ^ k₀) • up K (π *ᵥ e) := fun e => by
      rw [hψ, map_smul, matrix_linear_map_on_up, smul_smul, mul_comm]
    have e2 : ψ ((u / y) • up K (c • p₀)) = (u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)) := by
      rw [hψ, map_smul, matrix_linear_map_on_up, smul_smul]
      congr 1
      ring
    have eval_one_neg_three_sum_twelve : ψ (w, u * θ * y) = (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y) := by
      rw [hψ, matrix_linear_map_apply_witt_vector_valuation_span]
      ext
      · rfl
      · simp only [Prod.smul_snd, smul_eq_mul]
        ring
    apply le_antisymm
    · rw [Submodule.span_le]
      have hT : ∀ g ∈ Submodule.span V (G : Set (multiplicative_submultiplicative K r)), ψ g ∈ Submodule.span V
          ((fun e => (u * τ ^ k₀) • up K e) '' {v | ν' b v ≤ 1} ∪
            {(u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)),
              (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y)}) := by
        intro g hg
        rw [h_deformation] at hg
        refine map_preserves_span_valuation_power_approximation ψ ?_ hg
        rintro g (⟨e, he, rfl⟩ | hg)
        · rw [e1]
          exact Submodule.subset_span (Or.inl ⟨π *ᵥ e, (hle b e).trans he, rfl⟩)
        · rcases hg with rfl | rfl
          · rw [e2]
            exact Submodule.subset_span (Or.inr (Or.inl rfl))
          · rw [eval_one_neg_three_sum_twelve]
            exact Submodule.subset_span (Or.inr (Or.inr rfl))
      intro g hg
      rw [hG', Finset.coe_union, Finset.coe_union] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : scaled_valuation_on_sum_type π g₀ = (τ ^ k₀)⁻¹ • ψ g₀ := by
          rw [hψ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ g_nonzero_tau), one_smul]
        rw [SetLike.mem_coe, e]
        exact valuation_ring_smul_mem hinv (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : algebraMap Ω K t ^ k₀ • scaled_valuation_on_sum_type π g₀ = (algebraMap Ω K t ^ k₀ / τ ^ k₀) • ψ g₀ := by
          rw [hψ, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ g_nonzero_tau)]
        rw [SetLike.mem_coe, e]
        exact valuation_ring_smul_mem main_approximation_existence_e7_padic_matrix_and_dense_action (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have h_choose_property := (Finset.mem_product.1 hq).1
        have e : s i • up K q = (s i / u) • ((u * τ ^ k₀) • up K ((sup_det_log_bound b ^ k₀)⁻¹ • q)) := by
          rw [up_map_scalar_commute ht b k₀ u q, smul_smul, div_mul_cancel₀ _ hu0]
        rw [SetLike.mem_coe, e]
        exact valuation_ring_smul_mem (ratio_in_valuation_subring_witt_vector_valuation_span hG V hs hu i) (Submodule.subset_span (Or.inl
          ⟨_, norm_bound_implies_unit block_sign_matrix b ((hB b).1 q h_choose_property).2, rfl⟩))
    · rw [Submodule.span_le]
      rintro g (⟨e, he, rfl⟩ | hg)
      · obtain ⟨i₀, hi₀, h_u0_le_u⟩ := exists_nonzero_component_integral hG V hs hu
        obtain ⟨a, ha, hae⟩ := (hB b).2 (sup_det_log_bound b ^ k₀ • e) Submodule.mem_top (unit_norm_scaling_bound block_sign_matrix b k₀ he)
        have hsum : (u * τ ^ k₀) • up K e =
            ∑ q ∈ B, algebraMap Ω K (a q) • ((u / s i₀) • (s i₀ • up K q)) := by
          simp_rw [smul_smul (u / s i₀), div_mul_cancel₀ _ hi₀, smul_comm _ u, ← Finset.smul_sum,
            ← up_finite_sum, ← hae, up_commutes_with_smul, smul_smul, map_pow]
          rfl
        show (u * τ ^ k₀) • up K e ∈ _
        rw [hsum]
        refine Submodule.sum_mem _ fun q hq => valuation_ring_smul_mem (hV _ (ha q)) (valuation_ring_smul_mem h_u0_le_u ?_)
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(q, i₀), Finset.mem_product.2 ⟨hq, Finset.mem_univ _⟩, rfl⟩)))
      · rcases hg with rfl | rfl
        · rw [SetLike.mem_coe, ← e2]
          exact germ_weighted_count _ (h_deformation ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [SetLike.mem_coe, ← eval_one_neg_three_sum_twelve]
          exact germ_weighted_count _ (h_deformation ▸ Submodule.subset_span (Or.inr (Or.inr rfl)))
  · refine ⟨Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)), ?_⟩
    intro V hV u' hu' g hg
    obtain ⟨b, hb⟩ := (hU V).1.1 hV
    obtain ⟨u, hu⟩ := (hG K V).1 (mk_word s)
    obtain ⟨last_component_3, hinv, main_approximation_existence_e7_padic_matrix_and_dense_action, g_nonzero_tau⟩ := special_element_powers_integral hG ht b V ((hU V).2 b hb) k₀
    have hu0 := derivation_unit_nonzero hG V hu
    have h_u_prime_ne_zero := derivation_unit_nonzero hG V hu'
    set τ := algebraMap Ω K (sup_det_log_bound b) with hτ
    have hgen := derivation_power_scaling hG V hu last_component_3 k₀
    have frame_derivative_formula : V.valuation u' = V.valuation (u * τ ^ k₀) := (((hG K V).2.1 _ _ hgen).2.2.1 u').1 hu'
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ (a : K) (S : Set K), S ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) →
        a / (u * τ ^ k₀) ∈ V → Submodule.span V ((fun f => a • ratio_pair A A' f) '' S) ≤
          Submodule.span V ((fun f => u' • ratio_pair A A' f) ''
            ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)))) := by
      intro a S hS ha
      refine span_inequality_via_ratio_in_V _ hS h_u_prime_ne_zero ?_
      have hm : u * τ ^ k₀ / u' ∈ V := (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h_u_prime_ne_zero).1 frame_derivative_formula.ge
      have e : a / u' = a / (u * τ ^ k₀) * (u * τ ^ k₀ / u') := by
        field_simp
      rw [e]
      exact mul_mem ha hm
    have cont_diff_eventually : (Ψ : Set K) ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
      rw [Finset.coe_union]
      exact Set.subset_union_left
    simp only [Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [twist_compatibility_with_matrix_map π hκ]
      refine eval2_homogeneous_scaling_compatible_embedding_lifting u _ cont_diff_eventually ?_ (hΨ V hV u hu g₀ hg₀)
      rw [div_mul_cancel_left₀ hu0]
      exact hinv
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [← linear_map_from_kappa_apply, map_smul, linear_map_from_kappa_apply, twist_compatibility_with_matrix_map π hκ]
      refine eval2_homogeneous_scaling_compatible_embedding_lifting (algebraMap Ω K t ^ k₀ * u) _ cont_diff_eventually ?_ ?_
      · rw [mul_comm (algebraMap Ω K t ^ k₀) u, mul_div_mul_left _ _ hu0]
        exact main_approximation_existence_e7_padic_matrix_and_dense_action
      · refine map_preserves_span_valuation_power_approximation (algebraMap Ω K t ^ k₀ • (LinearMap.id : (K × K) →ₗ[K] K × K)) ?_
          (hΨ V hV u hu g₀ hg₀)
        rintro _ ⟨f, hf, rfl⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
    · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have h_choose_property := (Finset.mem_product.1 hq).1
      obtain ⟨c, h_intro_36, hc⟩ := morphism_evaluation_at_points b
      have hm := hc _ (norm_bound_implies_unit block_sign_matrix b ((hB b).1 q h_choose_property).2)
      rw [derivation_scaling_formula hD c (htc c) (special_element_nonzero ht b) k₀ κ' hu0 (s i) q]
      refine valuation_ring_smul_mem (mul_mem (ratio_in_valuation_subring_witt_vector_valuation_span hG V hs hu i) (hb _ hm)) ?_
      refine eval2_homogeneous_scaling_compatible_embedding_lifting (u * τ ^ k₀) {algebraMap Ω K (t - algebraMap L Ω c)} ?_ ?_ (Submodule.subset_span ⟨_, rfl, rfl⟩)
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h_intro_36)
      · rw [div_self (mul_ne_zero hu0 (pow_ne_zero _ g_nonzero_tau))]
        exact one_mem V

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
