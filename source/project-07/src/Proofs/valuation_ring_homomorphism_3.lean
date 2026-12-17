module
public import Proofs.derivation_extension_bounds
public import Proofs.valuation_size_axioms
public import Proofs.fast_growing_iterate_bounds
public import Proofs.homogeneous_integrality

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.main_implication_framework bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

section Val
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  rw [dite_eq_left (z.A.mul_mem hx hy), dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

private theorem valuation_sends_integers_to_integers (m : ℤ) : z.val (m : K) = m := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  rw [dite_eq_left (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val (1 : K) = 1 := by simpa using valuation_sends_integers_to_integers z 1

private theorem rel_inv_eq_inv_val {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx', mul_inv_cancel₀ h0]
  exact valuation_maps_one_to_one_valuation_ring_hom_and_derivations z

end Val

private theorem absval_int_le_natAbs_absolute_value_height_bounds {F : Type} [Field F] (w : AbsoluteValue F ℝ) (m : ℤ) : w (m : F) ≤ m.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using w.apply_nat_le_self n
  · simpa [AbsoluteValue.map_neg] using w.apply_nat_le_self n

theorem lift_preservation_main_result_approximation_derivation_extension : lift_preserves_property_h_approximation_derivation_extension := by
  intro G G' hL hS hR E g α β _ _ a b ha hb H F _ _ z w hz hw
  classical
  have hG := hL.1
  have h_extra_19 := hS.1
  have h_pos_zero_two : ∀ {i : ℕ}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => Lift.le hL le_rfl hi
  have mem_adjoin : ∀ {i : ℕ} {f : E.K}, i ≤ 99 → bounded_dependence_with_constant (G^[i] g) E.y f → f ∈ z.A :=
    fun hi hf => hz _ (approximation_monotone_in_degree_approximation_ring_operations (h_pos_zero_two hi) hf)
  obtain ⟨k₁, hk₁⟩ : ∃ k, b k ≠ 0 := by
    obtain ⟨k, hk⟩ := H ⊤ (fun _ => trivial) (fun _ => trivial)
    refine ⟨k, fun h0 => ?_⟩
    rw [h0, map_zero, Valuation.map_zero] at hk
    exact absurd hk (not_le.2 zero_lt_one)
  have hinv : ∀ k, bounded_dependence_with_constant (G^[1] g) E.y (b k)⁻¹ := fun k =>
    (h_extra_19 E g (b k) (b k) (hb.2.2 k) (hb.2.2 k)).2.2.2.1
  have bound_le_t : ∀ k, b k ∈ z.A := fun k => mem_adjoin (i := 0) (by norm_num) (hb.2.2 k)
  have h_approximation_cond : ∀ k, (b k)⁻¹ ∈ z.A := fun k => mem_adjoin (by norm_num) (hinv k)
  have h_z_nonzero : ∀ k, b k ≠ 0 → z.val (b k) ≠ 0 := fun k hk h0 => by
    have := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (bound_le_t k) (h_approximation_cond k)
    rw [mul_inv_cancel₀ hk, h0, zero_mul] at this
    exact one_ne_zero ((valuation_maps_one_to_one_valuation_ring_hom_and_derivations z).symm.trans this)
  have : Nonempty β := ⟨k₁⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => w (z.val (b k))
  have hb₀ : b k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀ k₁
    have h2 : z.val (b k₀) = 0 := by
      rw [h0]; simpa using valuation_sends_integers_to_integers z (K := E.K) 0
    rw [h2, map_zero] at h1
    exact absurd h1 (not_le.2 (w.pos (h_z_nonzero k₁ hk₁)))
  have hv₀ := h_z_nonzero k₀ hb₀
  have hw₀ : 0 < w (z.val (b k₀)) := w.pos hv₀
  let c : Empty → E.K := fun e => e.elim
  let y : α ⊕ β → E.K := Sum.elim a fun k => b k * (b k₀)⁻¹
  have hq : ∀ k, bounded_dependence_with_constant (G^[2] g) E.y (b k * (b k₀)⁻¹) := fun k => by
    rw [show G^[2] g = G (G^[1] g) from Function.iterate_succ_apply' G 1 g]
    exact (h_extra_19 E (G^[1] g) (b k) (b k₀)⁻¹ (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g) (hb.2.2 k)) (hinv k₀)).2.1
  have hcard : card E.τ ≤ G^[2] g := hb.1.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)
  have hFc : E.good_tuple_structure_truncated_gauge_approximation (G^[2] g) c := ⟨hcard, by simp, fun l => l.elim⟩
  have pair_weight_measure_pos : E.good_tuple_structure_truncated_gauge_approximation (G^[2] g) y := by
    refine ⟨hcard, ?_, ?_⟩
    · rw [Fintype.card_sum]
      exact hG.up (hG.c_plus_8_le_C (i := 0) ha.2.1 hb.2.1) (by norm_num)
    · rintro (i | k)
      · exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g) (ha.2.2 i)
      · exact hq k
  have hρ : bounded_dependence_with_constant (G^[2] g) E.y (b k₀)⁻¹ := approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) (hinv k₀)
  have hgen : ∀ q : ℚ, (q : E.K) ∈ Algebra.adjoin (gen c) (Set.range y) := fun q => by
    have h1 : (q : E.K) ∈ gen c := by simp
    exact (Algebra.adjoin (gen c) (Set.range y)).algebraMap_mem (⟨(q : E.K), h1⟩ : gen c)
  have hsub : ∀ V : ValuationSubring E.K, (Algebra.adjoin (gen c) (Set.range y) : Set E.K) ⊆ V →
      (b k₀)⁻¹ ∈ V := by
    intro V hV
    by_contra hnot
    obtain ⟨O, hO⟩ := exists_extension_to_algebraic_closure V
    obtain ⟨k, hk⟩ := H O (fun q => by
        rw [← map_ratCast (algebraMap E.K (AlgebraicClosure E.K)) q, hO]
        exact hV (hgen q))
      (fun i => (hO _).2 (hV (Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩)))
    have h_dim_bound : b k ≠ 0 := by
      rintro h0
      rw [h0, map_zero, Valuation.map_zero] at hk
      exact absurd hk (not_le.2 zero_lt_one)
    have hx : algebraMap E.K (AlgebraicClosure E.K) (b k) ≠ 0 := (map_ne_zero _).2 h_dim_bound
    rw [Valuation.one_le_val_iff _ hx, ValuationSubring.valuation_le_one_iff, ← map_inv₀, hO] at hk
    have hqV : b k * (b k₀)⁻¹ ∈ V := hV (Algebra.subset_adjoin ⟨Sum.inr k, rfl⟩)
    apply hnot
    have := V.mul_mem _ _ hk hqV
    rwa [← mul_assoc, inv_mul_cancel₀ h_dim_bound, one_mul] at this
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (b k₀)⁻¹ := by
    set A := Algebra.adjoin (gen c) (Set.range y)
    have hmem : (b k₀)⁻¹ ∈ ⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring :=
      Subring.mem_iInf.2 fun V => hsub V.1 V.2
    rw [iInf_valuationSubring_superset] at hmem
    obtain ⟨p, hp, hpx⟩ := hmem
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    refine ⟨p.map (Subring.inclusion hle), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨S, h_finite, pure_shimura_hypothesis, h_exists_bound⟩ := hR E (G^[2] g) Empty (α ⊕ β) c y (b k₀)⁻¹ hFc pair_weight_measure_pos hρ hint
  have h_house_bound_5 : ∀ s ∈ S, bounded_dependence_with_constant (G^[3] g) E.y s := fun s hs => by
    rw [Function.iterate_succ_apply' G 2 g]
    exact h_finite.2 s hs
  have hc0 : gen c = ⊥ := by
    show IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have log_height_rational_bound : ∀ s ∈ S, ∃ r : ℚ, algebraMap ℚ E.K r = s := fun s hs =>
    IntermediateField.mem_bot.1 (hc0 ▸ pure_shimura_hypothesis s hs)
  choose r hr using log_height_rational_bound
  have hden : ∀ s (hs : s ∈ S), (r s hs).den ≤ 2 ^ G^[3] g ∧ (r s hs).num.natAbs ≤ 2 ^ (2 * G^[3] g) :=
    fun s hs => bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.integrality_height_bounds.algebraic_independent_rational_height E.indep _ (by rw [hr]; exact h_house_bound_5 s hs)
  set N := ∏ s ∈ S.attach, (r s.1 s.2).den
  have h_pos_n : 0 < N := Finset.prod_pos fun s _ => (r s.1 s.2).den_pos
  have hdvd : ∀ s (hs : s ∈ S), (r s hs).den ∣ N := fun s hs =>
    Finset.dvd_prod_of_mem (fun s : S => (r s.1 s.2).den) (Finset.mem_attach _ ⟨s, hs⟩)
  have h2 : 2 ≤ G^[3] g := by have := hG.sum_le_iterate_bound 3 g; omega
  have h4 : 2 ^ G^[3] g ≤ G^[4] g := hG.two_pow_le_next_iterate (i := 3) le_rfl
  have hN : N ≤ G^[5] g := by
    have hc : S.attach.card ≤ G^[4] g := by
      rw [Finset.card_attach]
      exact hG.up (i := 3) (by rw [Function.iterate_succ_apply' G 2 g]; exact h_finite.1) (by norm_num)
    calc N ≤ (2 ^ G^[3] g) ^ S.attach.card := Finset.prod_le_pow_card _ _ _ fun s _ => (hden s.1 s.2).1
      _ ≤ (G^[4] g) ^ (G^[4] g) :=
          (Nat.pow_le_pow_right (Nat.one_le_two_pow) hc).trans (Nat.pow_le_pow_left h4 _)
      _ ≤ G^[5] g := hG.two_pow_q_le_C le_rfl le_rfl
  set M := N * 2 ^ (2 * G^[3] g) with matrix_def_proof
  have hM : G (G^[2] g) * M ≤ G' g := by
    have h5 : 2 ^ (2 * G^[3] g) ≤ G^[5] g := hG.two_pow_le_next_iterate (hG.entropy_subadditive (i := 3) h2 le_rfl)
    have reduction_coordinate_height_dichotomy : M ≤ G^[6] g := hG.entropy_subadditive hN h5
    rw [← Function.iterate_succ_apply' G 2 g]
    exact h_pos_zero_two (i := 7) (by norm_num) |>.trans' (hG.entropy_subadditive (hG.up (i := 3) le_rfl (by norm_num)) reduction_coordinate_height_dichotomy)
  have hSA : ∀ s ∈ S, s ∈ z.A := fun s hs => mem_adjoin (i := 3) (by norm_num) (h_house_bound_5 s hs)
  have h_intro_var_20 : ∀ s (hs : s ∈ S), z.val s * (N : F) = (((r s hs).num * (N / (r s hs).den : ℕ) : ℤ) : F) := by
    intro s hs
    have h1 : s * (((r s hs).den : ℤ) : E.K) = ((r s hs).num : E.K) := by
      obtain ⟨q, hq⟩ : ∃ q : ℚ, q = r s hs := ⟨_, rfl⟩
      have hrs := hr s hs
      rw [← hq] at hrs ⊢
      rw [← hrs]
      calc algebraMap ℚ E.K q * ((q.den : ℤ) : E.K) = algebraMap ℚ E.K (q * ((q.den : ℤ) : ℚ)) := by
            rw [map_mul, map_intCast]
        _ = (q.num : E.K) := by rw [Int.cast_natCast, Rat.mul_den_eq_num, map_intCast]
    have h2 := congrArg z.val h1
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hSA s hs) (intCast_mem _ _), valuation_sends_integers_to_integers, valuation_sends_integers_to_integers] at h2
    have h3 : (N : F) = (((r s hs).den : ℤ) : F) * ((N / (r s hs).den : ℕ) : F) := by
      rw [Int.cast_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd s hs)]
    rw [h3, ← mul_assoc, h2, Int.cast_mul, Int.cast_natCast]
  have h_eval_eq_one : 0 < w (N : F) := w.pos (Nat.cast_ne_zero.2 h_pos_n.ne')
  have hyA : ∀ i, y i ∈ z.A := by
    rintro (i | k)
    · exact mem_adjoin (i := 0) (by norm_num) (ha.2.2 i)
    · exact mem_adjoin (i := 2) (by norm_num) (hq k)
  have hy1 : ∀ i, w (z.val (y i)) ≤ 1 := by
    rintro (i | k)
    · exact hw i
    · show w (z.val (b k * (b k₀)⁻¹)) ≤ 1
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (bound_le_t k) (h_approximation_cond k₀), rel_inv_eq_inv_val z (bound_le_t k₀) (h_approximation_cond k₀) hb₀, map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one hw₀).2 (hk₀ k)
  have h_scaled_variance : w (z.val (b k₀)⁻¹) = (w (z.val (b k₀)))⁻¹ := by
    rw [rel_inv_eq_inv_val z (bound_le_t k₀) (h_approximation_cond k₀) hb₀, map_inv₀]
  have h_witness_27 : ∀ s (hs : s ∈ S), w (z.val s) * w (N : F) = w ((((r s hs).num * (N / (r s hs).den : ℕ) : ℤ)) : F) :=
    fun s hs => by rw [← map_mul, h_intro_var_20 s hs]
  refine ⟨N, hN.trans (h_pos_zero_two (by norm_num)), h_pos_n, k₀, ?_⟩
  unfold defect_quantity
  split_ifs with hna
  ·
    have h_integrable_chi_q : ∀ m : ℤ, w (m : F) ≤ 1 := fun m =>
      hna.apply_intCast_le_one (by simp) w.map_one (fun x => w.map_neg x)
    have one_le_inv_2 : 1 ≤ 1 / w (N : F) :=
      (one_le_div h_eval_eq_one).2 (by simpa using h_integrable_chi_q N)
    have h_w_bound_5 : ∀ s ∈ S, w (z.val s) ≤ 1 / w (N : F) := fun s hs =>
      (le_div_iff₀ h_eval_eq_one).2 ((h_witness_27 s hs).trans_le (h_integrable_chi_q _))
    have h := (h_exists_bound F z hSA hyA (h_approximation_cond k₀) w _ one_le_inv_2 h_w_bound_5 hy1).2 hna
    rw [h_scaled_variance, inv_eq_one_div, div_le_div_iff₀ hw₀ h_eval_eq_one, one_mul, one_mul] at h
    rw [one_mul]
    exact h
  ·
    have hMN : (N : ℝ) ≤ M := by
      rw [matrix_def_proof]; exact_mod_cast Nat.le_mul_of_pos_right N (Nat.two_pow_pos _)
    have one_le_inv_2 : 1 ≤ (M : ℝ) / w (N : F) :=
      (one_le_div h_eval_eq_one).2 ((w.apply_nat_le_self N).trans hMN)
    have h_w_bound_5 : ∀ s ∈ S, w (z.val s) ≤ (M : ℝ) / w (N : F) := by
      intro s hs
      refine (le_div_iff₀ h_eval_eq_one).2 ((h_witness_27 s hs).trans_le ((absval_int_le_natAbs_absolute_value_height_bounds w _).trans ?_))
      rw [Int.natAbs_mul, Int.natAbs_natCast, matrix_def_proof, mul_comm N]
      exact_mod_cast Nat.mul_le_mul (hden s hs).2 (Nat.div_le_self _ _)
    have h := (h_exists_bound F z hSA hyA (h_approximation_cond k₀) w _ one_le_inv_2 h_w_bound_5 hy1).1
    rw [h_scaled_variance] at h
    have h_comap_aeval : (G (G^[2] g) : ℝ) * M ≤ G' g := by exact_mod_cast hM
    calc w (N : F) = (w (z.val (b k₀)))⁻¹ * (w (N : F) * w (z.val (b k₀))) := by field_simp
      _ ≤ (G (G^[2] g) : ℝ) * (M / w (N : F)) * (w (N : F) * w (z.val (b k₀))) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = (G (G^[2] g) : ℝ) * M * w (z.val (b k₀)) := by field_simp
      _ ≤ G' g * w (z.val (b k₀)) := mul_le_mul_of_nonneg_right h_comap_aeval hw₀.le

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
