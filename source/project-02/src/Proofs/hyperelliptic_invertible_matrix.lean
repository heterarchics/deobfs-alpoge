import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2
import Proofs.norm_vector_existence

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField invertible_matrix_existence
open scoped NNReal Classical

theorem hyperelliptic_data_implies_invertible_matrix : implication_h_to_invertible_matrix := by
  intro k valuation_extension_property_via_adjoin L Ω _ _ _ t hB r ν P a hν ha
  have extended_model := k.local_existence_main hB
  obtain ⟨N, r', e, h_deformation, log_height_rational_bound, -⟩ := hν.2
  obtain ⟨k₀, hk⟩ := valuation_extension_property_via_adjoin.module_approximation L Ω t hB (Fin (r + 1) → Ω) ν ⊤ hν
  obtain ⟨A, hA⟩ := hk k₀ le_rfl
  have co_intertwining : ∀ v : Fin (r + 1) → Ω, ∃ α : Fin r' → Ω, ∑ i, α i • e i = v := fun v =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (h_deformation ▸ Submodule.mem_top)
  choose co co_intertwining using co_intertwining
  obtain ⟨N', hNN', hN'⟩ : ∃ N' : finite_intermediate_fields L t, N.1 ≤ N'.1 ∧ ∀ v ∈ A ∪ P, ∀ i, co v i ∈ N'.1 := by
    obtain ⟨N', h1, h2, -⟩ := extended_model.level N ((A ∪ P).biUnion fun v => Finset.univ.image (co v))
    exact ⟨N', h1, fun v frame_derivative_formula i => h2 _ (Finset.mem_biUnion.2 ⟨v, frame_derivative_formula, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩
  obtain ⟨s, hs⟩ := extended_model.finite N' (fun b => b.1 a = 1) ⟨a, ha, fun b hb => hb⟩
  obtain ⟨b₀⟩ := k.nonempty_scheme_height_bounds hB
  have height_of_finite_family_nonneg : t ≠ 0 := hB.trans.ne_zero
  let τ : ring_hom_data L t → Ω := fun b => if b.1 t ≤ 1 then 1 else t ^ k₀
  have g_nonzero_tau : ∀ b, τ b ≠ 0 := fun b => by
    dsimp only [τ]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ height_of_finite_family_nonneg
  have hτ : ∀ b : ring_hom_data L t, b.1 (τ b) = max 1 (b.1 t) ^ k₀ := fun b => by
    dsimp only [τ]
    split_ifs with h
    · simp [max_eq_left h]
    · rw [map_pow, max_eq_right (not_le.1 h).le]
  have hpos : ∀ b : ring_hom_data L t, 0 < max 1 (b.1 t) ^ k₀ := fun b =>
    pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hQ : ∀ (b : ring_hom_data L t) (q : A), ν b ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) ≤ 1 := fun b q => by
    rw [nat_smul (hν.1 b), map_inv₀, hτ, inv_mul_le_iff₀ (hpos b), mul_one]
    exact ((hA b).1 q q.2).2
  have hgen : ∀ (b : ring_hom_data L t) (v : Fin (r + 1) → Ω), ν b v ≤ 1 → ∃ c : A → Ω, (∀ q, b.1 (c q) ≤ 1) ∧
      v = ∑ q, c q • ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) := by
    intro b v frame_derivative_formula
    obtain ⟨c, hc, h_s_c_ne_zero⟩ := (hA b).2 (τ b • v) Submodule.mem_top
      (by rw [nat_smul (hν.1 b), hτ]; exact mul_le_of_le_one_right' frame_derivative_formula)
    refine ⟨fun q => c q, fun q => hc q, ?_⟩
    have hv' : v = (τ b)⁻¹ • (τ b • v) := by rw [smul_smul, inv_mul_cancel₀ (g_nonzero_tau b), one_smul]
    rw [hv', h_s_c_ne_zero, Finset.smul_sum, Finset.sum_coe_sort A (fun q => c q • ((τ b)⁻¹ • q))]
    exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _
  have hunit : ∀ (b : ring_hom_data L t) (p : Fin (r + 1) → Ω), p ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ ν b (c • p) = 1 :=
    fun b p hp => unit_exists_in_ring (hν.1 b) hp
  choose! cn h_cn_nonneg derivation_valuation_transfer_from_hypotheses using hunit
  have sieve_exists : (Pi.single 0 1 : Fin (r + 1) → Ω) ≠ 0 := by
    intro h
    simpa using congr_fun h 0
  let Con : Finset (ring_hom_data L t × (Fin (r + 1) → Ω)) :=
    insert (b₀, cn b₀ (Pi.single 0 1) • Pi.single 0 1)
      ((s ×ˢ P.filter (· ≠ 0)).image fun x => (x.1, cn x.1 x.2 • x.2))
  have operator_sum_decomp : ∀ x ∈ Con, ν x.1 x.2 = 1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact derivation_valuation_transfer_from_hypotheses b₀ _ sieve_exists
    · obtain ⟨⟨b, p⟩, hmem, rfl⟩ := Finset.mem_image.1 hx
      exact derivation_valuation_transfer_from_hypotheses b p (Finset.mem_filter.1 (Finset.mem_product.1 hmem).2).2
  obtain ⟨h, hη, h_witness_3⟩ := norm_vector_existence k hB hν.1 e N' A co co_intertwining (fun v frame_derivative_formula => hN' v (Finset.mem_union_left _ frame_derivative_formula))
    τ hQ hgen Con operator_sum_decomp r le_rfl
  have hli : LinearIndependent Ω h := by
    have h1 := (h_witness_3 _ (Finset.mem_insert_self _ _)).linear_independent_preserved
    have h2 : LinearIndependent Ω (fun j => (τ b₀)⁻¹ • h j) := by
      simpa using h1.comp Fin.succ (Fin.succ_injective _)
    have h3 := h2.units_smul (fun _ => Units.mk0 (τ b₀) (g_nonzero_tau b₀))
    convert h3 using 1
    funext j
    simp [Units.smul_def, smul_smul, g_nonzero_tau b₀]
  have kernel_nonzero : Submodule.span Ω (Set.range h) ≠ ⊤ := by
    intro htop
    have h1 : finrank Ω (Submodule.span Ω (Set.range h)) ≤ r := by
      simpa [Set.finrank] using finrank_range_le_card (R := Ω) h
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span Ω (Set.range h) := by
    by_contra hc
    exact kernel_nonzero (eq_top_iff.2 fun x _ => not_not.1 fun hx => hc ⟨x, hx⟩)
  refine ⟨Matrix.of (Fin.snoc h w), ?_, ?_⟩
  · have h_ring_extension : LinearIndependent Ω (Fin.snoc h w : Fin (r + 1) → Fin (r + 1) → Ω) :=
      linearIndependent_finSnoc.2 ⟨hli, hw⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of (Fin.snoc h w))).1 h_ring_extension)).ne_zero
  intro b' hb' p hp v frame_derivative_formula
  have h_witt_vector_def : (fun i : Fin r => Matrix.of (Fin.snoc h w) i.castSucc) = h := by
    funext i
    show (Fin.snoc h w : Fin (r + 1) → Fin (r + 1) → Ω) i.castSucc = h i
    simp
  rw [h_witt_vector_def] at frame_derivative_formula
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 frame_derivative_formula
  obtain ⟨b, hbs, h_c_prime_3⟩ := (hs b').resolve_left hb'
  obtain ⟨γ, hγ⟩ := extended_model.conj N' b b' fun x hx => (h_c_prime_3 x hx).symm
  have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
  have homogeneous_component_preserved_under_move := log_height_rational_bound (quadratic_integral_bound hNN' γ) b b' fun x => by rw [coercion_compat_galois_action]; exact hγ x
  choose η h_size_component h_eta_cont_diff using hη
  have h_prime_contains : ∀ n, co p n ∈ N'.1 := hN' p (Finset.mem_union_right _ hp)
  have h_in_span_6 : ∀ d' : Fin r → Ω, p + ∑ j, d' j • h j = ∑ n, (co p n + ∑ j, d' j * η j n) • e n := by
    intro d'
    simp only [h_eta_cont_diff, add_smul, Finset.sum_add_distrib, Finset.sum_smul, mul_smul, Finset.smul_sum, co_intertwining p]
    rw [Finset.sum_comm]
  have e1 : ν b' p = ν b p := by
    conv_lhs => rw [← co_intertwining p]
    rw [homogeneous_component_preserved_under_move]
    congr 1
    conv_rhs => rw [← co_intertwining p]
    exact Finset.sum_congr rfl fun n _ => by rw [coercion_compat_galois_action, hfix _ (h_prime_contains n)]
  have e2 : ν b' (p + ∑ j, d j • h j) = ν b (p + ∑ j, γ (d j) • h j) := by
    rw [h_in_span_6 d, homogeneous_component_preserved_under_move, h_in_span_6 fun j => γ (d j)]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [coercion_compat_galois_action, map_add, map_sum, map_mul, hfix _ (h_prime_contains n), hfix _ (h_size_component _ n)]
  rw [e1, e2]
  by_cases hp0 : p = 0
  · rw [hp0, valuation_zero_valuation_nonarchimedean_properties (hν.1 b)]
    exact zero_le
  have hx : (b, cn b p • p) ∈ Con := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨(b, p), Finset.mem_product.2 ⟨hbs, Finset.mem_filter.2 ⟨hp, hp0⟩⟩, rfl⟩)
  have hmem : cn b p • ∑ j, γ (d j) • h j ∈ Submodule.span Ω (Set.range fun j => (τ b)⁻¹ • h j) := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    have : h j = τ b • ((τ b)⁻¹ • h j) := by rw [smul_smul, mul_inv_cancel₀ (g_nonzero_tau b), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h4 := invertible_matrix_existence.orthogonal_basis.norm_monotone_add_span (h_witness_3 _ hx) hmem
  rw [← smul_add, nat_smul (hν.1 b), nat_smul (hν.1 b)] at h4
  exact le_of_mul_le_mul_left h4 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_cn_nonneg b p hp0)))

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
