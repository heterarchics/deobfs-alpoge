import Proofs.flat_approximation
import Proofs.height_log_norm_identity

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace flat_height_summation
variable {F : Type} [Field F] [NumberField F]

theorem height_one_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ top_val v := Real.log_natCast_nonneg _

theorem mem_ideal_pow_iff_le_val (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (n : ℕ) :
    z ∈ v.asIdeal ^ n ↔ n ≤ to_fin_conversion v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, to_fin_conversion]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem valuation_ultrametric_inequality (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (to_fin_conversion v x) (to_fin_conversion v y) ≤ to_fin_conversion v (x + y) := by
  rw [← mem_ideal_pow_iff_le_val v hxy]
  exact Ideal.add_mem _ ((mem_ideal_pow_iff_le_val v hx _).2 (min_le_left _ _)) ((mem_ideal_pow_iff_le_val v hy _).2 (min_le_right _ _))

theorem valuation_neg_symmetry (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : to_fin_conversion v (-z) = to_fin_conversion v z := by
  unfold to_fin_conversion
  rw [Ideal.span_singleton_neg]

theorem log_abs_norm_sum_formula {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → v ∈ S) :
    ∑ v ∈ S, (multiplicity v.asIdeal I : ℝ) * top_val v = Real.log (Ideal.absNorm I) := by
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal ^ multiplicity v.asIdeal I) ⊆
      (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v frame_derivative_formula
    apply hS
    by_contra h
    apply frame_derivative_formula
    have h0 : multiplicity v.asIdeal I = 0 := by
      by_contra h0
      exact h (dvd_trans (dvd_pow_self _ h0) (pow_multiplicity_dvd _ _))
    simp only [h0, pow_zero]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfac
  have hN : (Ideal.absNorm I : ℝ) = ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ multiplicity v.asIdeal I := by
    calc (Ideal.absNorm I : ℝ) = (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal I) : ℝ) := by
          rw [hfac]
      _ = _ := by rw [map_prod, Nat.cast_prod]; simp only [map_pow, Nat.cast_pow]
  have kernel_nonzero : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v h =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  rw [hN, Real.log_prod (fun v _ => pow_ne_zero _ (kernel_nonzero v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.log_pow, top_val]

theorem log_norm_sum_formula_flat_valuation_identities {z : 𝓞 F} (hz : z ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ S) :
    ∑ v ∈ S, (to_fin_conversion v z : ℝ) * top_val v = Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h := log_abs_norm_sum_formula hs S (fun v frame_derivative_formula => hS v (Ideal.dvd_span_singleton.mp frame_derivative_formula))
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

theorem log_norm_infinite_place_decomposition {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem place_bounded_by_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem infinite_place_add_triangle_ineq (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem infinite_place_sub_triangle_ineq (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem place_value_bounds_2 {X Y Z M θ : ℝ} (hX : 0 < X) (hY : 0 < Y) (morphism_evaluation_at_points : 0 < Z) (h_triangle : Z ≤ X + Y)
    (h_y_le_z_add_x : Y ≤ Z + X) (h_x_le_z_plus_y : X ≤ Z + Y) (h_log_x_le_theta : Real.log X ≤ θ) (log_y_bound : Real.log Y ≤ θ)
    (h_map_eq_4 : Real.log Z ≤ θ) (hM : M = X ∨ M = Y ∨ M = Z) (subalgebra_from_hypotheses : M ≤ X) (h_defect_bound : M ≤ Y) (h_m_le_z_2 : M ≤ Z)
    (independent_on_Z : θ - 3 ≤ Real.log (max X Y)) :
    θ - 4 ≤ Real.log (max X Z) ∧
    3 * Real.log (max X Z) - 8 ≤ Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ∧
    Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ≤ 3 * θ := by
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl : ∀ {U V : ℝ}, 0 < U → 0 < V → U ≤ 2 * V → Real.log U ≤ Real.log 2 + Real.log V := by
    intro U V hU hV h
    rw [← Real.log_mul two_ne_zero hV.ne']
    exact Real.log_le_log hU h
  have max_pos : 0 < max X Z := lt_max_of_lt_left hX
  have h_max_pos : 0 < max X Y := lt_max_of_lt_left hX
  refine ⟨?_, ?_, ?_⟩
  · have hle : max X Y ≤ 2 * max X Z :=
      max_le (by linarith [le_max_left X Z]) (by linarith [le_max_left X Z, le_max_right X Z])
    have := hl h_max_pos max_pos hle
    linarith
  · rcases hM with rfl | rfl | rfl
    · have hZ2 : Z ≤ 2 * Y := by linarith
      have := hl morphism_evaluation_at_points hY hZ2
      rw [max_eq_right h_m_le_z_2]
      linarith
    · have hX2 : X ≤ 2 * Z := by linarith
      have hZ2 : Z ≤ 2 * X := by linarith
      have h1 := hl hX morphism_evaluation_at_points hX2
      have h3 := hl morphism_evaluation_at_points hX hZ2
      rcases le_total X Z with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · have hX2 : X ≤ 2 * Y := by linarith
      have := hl hX hY hX2
      rw [max_eq_left subalgebra_from_hypotheses]
      linarith
  · rcases hM with rfl | rfl | rfl <;> linarith

theorem natural_number_triangle_bound {A B C o p m : ℕ} (k : Fin 3) (ho : ![A, B, C] k = o) (hp : ![B, A, A] k = p)
    (hA : A ≤ o) (hB : B ≤ o) (hC : C ≤ o) (he : o = p + m) (u1 : min A B ≤ C) (primrec_snd_unpair : min C A ≤ B)
    (witt_vector_generator_root_height_bounds_3_2 : min C B ≤ A) :
    A + B + C ≤ m + 3 * min A C ∧ min A C ≤ p ∧ (A = C → B = C → m = 0) := by
  fin_cases k <;> simp at ho hp <;> omega

theorem valuation_commutes_with_fin3_indexing (v : HeightOneSpectrum (𝓞 F)) (a b c : 𝓞 F) (k : Fin 3) :
    to_fin_conversion v (![a, b, c] k) = ![to_fin_conversion v a, to_fin_conversion v b, to_fin_conversion v c] k := by
  fin_cases k <;> rfl

theorem place_eval_fin3_vec (w : InfinitePlace F) (a b c : 𝓞 F) (k : Fin 3) :
    w ((![a, b, c] k : 𝓞 F) : F) = ![w (a : F), w (b : F), w (c : F)] k := by
  fin_cases k <;> rfl

theorem fin3_vec_entry_is_one_of_three (X Y Z : ℝ) (k : Fin 3) : ![X, Y, Z] k = X ∨ ![X, Y, Z] k = Y ∨ ![X, Y, Z] k = Z := by
  fin_cases k <;> simp

end flat_height_summation

open flat_height_summation in
theorem flat_height_summation_holds : flat_height_summation := by
  intro F _ _ x θ a b S j m j' hB hS hj hj'
  dsimp only
  obtain ⟨hxe, kernel_nonzero⟩ := hB.eq
  have ha : a ≠ 0 := fun h => kernel_nonzero (by simp [h])
  have hb : b ≠ 0 := fun h => kernel_nonzero (by simp [h])
  have hc : a + b ≠ 0 := fun h => kernel_nonzero (by simp [h])
  have hcF : ((a + b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hc
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hx : x = (a : F) / ((a + b : 𝓞 F) : F) := eq_div_of_mul_eq hcF hxe
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have finrank_pos_3 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have h_pair_5 : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have h_exists_bound : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hSc : ∀ v : HeightOneSpectrum (𝓞 F), a + b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_left _ _ h)
  have norm_eq_a := log_norm_sum_formula_flat_valuation_identities ha S h_pair_5
  rw [log_norm_infinite_place_decomposition ha] at norm_eq_a
  have h_sc_reaches := log_norm_sum_formula_flat_valuation_identities hb S h_exists_bound
  rw [log_norm_infinite_place_decomposition hb] at h_sc_reaches
  have h_n_ne_zero := log_norm_sum_formula_flat_valuation_identities hc S hSc
  rw [log_norm_infinite_place_decomposition hc] at h_n_ne_zero
  have log_norm_sum_formula := log_norm_sum_formula_flat_valuation_identities kernel_nonzero S (fun v h => (hS v).2 h)
  rw [log_norm_infinite_place_decomposition kernel_nonzero] at log_norm_sum_formula
  have hpa : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => w.pos_iff.mpr haF
  have hpb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => w.pos_iff.mpr hbF
  have hpc : ∀ w : InfinitePlace F, 0 < w ((a + b : 𝓞 F) : F) := fun w => w.pos_iff.mpr hcF
  have sum_base_change : ∑ v ∈ S, (to_fin_conversion v (a * b * (a + b)) : ℝ) * top_val v =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) := by
    rw [log_norm_sum_formula, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : ((a * b * (a + b) : 𝓞 F) : F) = (a : F) * (b : F) * ((a + b : 𝓞 F) : F) := by push_cast; ring
    rw [e, map_mul, map_mul, Real.log_mul (mul_pos (hpa w) (hpb w)).ne' (hpc w).ne',
      Real.log_mul (hpa w).ne' (hpb w).ne']
    ring
  have h_log_norm_identity := bounded_height_framework.F.height_log_norm_identity_main F a (a + b) hc
  unfold bounded_height_framework.F.cone_height at h_log_norm_identity
  rw [log_norm_infinite_place_decomposition hc] at h_log_norm_identity
  have hmax : ∀ w : InfinitePlace F, Real.log (w ((a + b : 𝓞 F) : F)) +
      Real.log (max 1 (w ((a : F) / ((a + b : 𝓞 F) : F)))) =
      Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    intro w
    have e : max 1 (w ((a : F) / ((a + b : 𝓞 F) : F))) =
        max (w (a : F)) (w ((a + b : 𝓞 F) : F)) / w ((a + b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpc w).le, div_self (hpc w).ne', max_comm]
    rw [e, Real.log_div (lt_max_of_lt_left (hpa w)).ne' (hpc w).ne']
    ring
  have h_extend_scalars_2 : d * diophantine_approximation_height_bounds.ht ((a : F) / ((a + b : 𝓞 F) : F)) + Real.log (Ideal.absNorm (Ideal.span {a, a + b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [h_log_norm_identity, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_add, hmax w]
  have h_deformation : Ideal.span {a, a + b} ≠ ⊥ := by
    intro h
    have hm : a + b ∈ Ideal.span {a, a + b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hc hm
  have hG := log_abs_norm_sum_formula h_deformation S
    (fun v frame_derivative_formula => hSc v ((Ideal.dvd_iff_le.mp frame_derivative_formula) (Ideal.subset_span (by simp))))
  have h_nonzero_conductor : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {a, a + b}) = min (to_fin_conversion v a) (to_fin_conversion v (a + b)) := by
    intro v
    have h1 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h2 : Ideal.span {a + b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h2]
    rfl
  simp only [h_nonzero_conductor] at hG
  have v_le_bound_expr : ∀ v ∈ S, (to_fin_conversion v a + to_fin_conversion v b + to_fin_conversion v (a + b) ≤ m v + 3 * min (to_fin_conversion v a) (to_fin_conversion v (a + b))) ∧
      min (to_fin_conversion v a) (to_fin_conversion v (a + b)) ≤ to_fin_conversion v (![b, a, a] (j v)) ∧
      (to_fin_conversion v a = to_fin_conversion v (a + b) → to_fin_conversion v b = to_fin_conversion v (a + b) → m v = 0) := by
    intro v frame_derivative_formula
    obtain ⟨h1, h2⟩ := hj v frame_derivative_formula
    have u1 := valuation_ultrametric_inequality v ha hb hc
    have primrec_snd_unpair : min (to_fin_conversion v (a + b)) (to_fin_conversion v a) ≤ to_fin_conversion v b := by
      have h := valuation_ultrametric_inequality v hc (neg_ne_zero.mpr ha) (by rw [show a + b + -a = b by ring]; exact hb)
      rwa [valuation_neg_symmetry, show a + b + -a = b by ring] at h
    have witt_vector_generator_root_height_bounds_3_2 : min (to_fin_conversion v (a + b)) (to_fin_conversion v b) ≤ to_fin_conversion v a := by
      have h := valuation_ultrametric_inequality v hc (neg_ne_zero.mpr hb) (by rw [show a + b + -b = a by ring]; exact ha)
      rwa [valuation_neg_symmetry, show a + b + -b = a by ring] at h
    exact natural_number_triangle_bound (j v) (valuation_commutes_with_fin3_indexing v a b (a + b) (j v)).symm (valuation_commutes_with_fin3_indexing v b a a (j v)).symm
      (h1 0) (h1 1) (h1 2) h2 u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
  have pos_log_bound : ∀ w : InfinitePlace F,
      θ - 4 ≤ Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) ∧
      3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8 ≤
        Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ∧
      Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤ 3 * θ := by
    intro w
    have h_triangle : w ((a + b : 𝓞 F) : F) ≤ w (a : F) + w (b : F) := by
      push_cast; exact infinite_place_add_triangle_ineq w _ _
    have h_y_le_z_add_x : w (b : F) ≤ w ((a + b : 𝓞 F) : F) + w (a : F) := by
      have h := infinite_place_sub_triangle_ineq w ((a + b : 𝓞 F) : F) (a : F)
      rwa [show ((a + b : 𝓞 F) : F) - (a : F) = (b : F) by push_cast; ring] at h
    have h_x_le_z_plus_y : w (a : F) ≤ w ((a + b : 𝓞 F) : F) + w (b : F) := by
      have h := infinite_place_sub_triangle_ineq w ((a + b : 𝓞 F) : F) (b : F)
      rwa [show ((a + b : 𝓞 F) : F) - (b : F) = (a : F) by push_cast; ring] at h
    have hθ : ∀ z : 𝓞 F, 0 < w (z : F) → log_house z ≤ θ → Real.log (w (z : F)) ≤ θ := fun z hz hl =>
      (Real.log_le_log hz ((place_bounded_by_house w _).trans (le_max_right 1 _))).trans hl
    have hM : w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (a : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (b : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w ((a + b : 𝓞 F) : F) := by
      rw [place_eval_fin3_vec]; exact fin3_vec_entry_is_one_of_three _ _ _ _
    have independent_on_Z : θ - 3 ≤ Real.log (max (w (a : F)) (w (b : F))) := by
      have h := Real.log_le_log (Real.exp_pos _) (hB.ge w)
      rwa [Real.log_exp] at h
    exact place_value_bounds_2 (hpa w) (hpb w) (hpc w) h_triangle h_y_le_z_add_x h_x_le_z_plus_y (hθ a (hpa w) hB.le.1)
      (hθ b (hpb w) hB.le.2.1) (hθ (a + b) (hpc w) hB.le.2.2.1) hM (hj' w 0) (hj' w 1) (hj' w 2) independent_on_Z
  have full_sum_bounds_and_degree_inequality : d * (θ - 4) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pos_log_bound w).1 (hmn w)
  have doubled_fin : 3 * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) -
      d * 8 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) := by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (pos_log_bound w).2.1 (hmn w)
    calc _ = (w.mult : ℝ) * (3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have index_type_sum_torus_fourier_theta_series : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤
      d * (3 * θ) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (pos_log_bound w).2.2 (hmn w)
    calc _ = (w.mult : ℝ) * (Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
          (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F)))) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have K1 : ∑ v ∈ S, ((min (to_fin_conversion v a) (to_fin_conversion v (a + b)) : ℕ) : ℝ) * top_val v ≤
      ∑ v ∈ S, (to_fin_conversion v (![b, a, a] (j v)) : ℝ) * top_val v := by
    refine Finset.sum_le_sum fun v frame_derivative_formula => mul_le_mul_of_nonneg_right ?_ (height_one_nonneg v)
    exact_mod_cast (v_le_bound_expr v frame_derivative_formula).2.1
  have K2 : ∑ v ∈ S, (to_fin_conversion v a : ℝ) * top_val v + ∑ v ∈ S, (to_fin_conversion v b : ℝ) * top_val v +
      ∑ v ∈ S, (to_fin_conversion v (a + b) : ℝ) * top_val v ≤
      ∑ v ∈ S, (m v : ℝ) * top_val v + 3 * ∑ v ∈ S, ((min (to_fin_conversion v a) (to_fin_conversion v (a + b)) : ℕ) : ℝ) * top_val v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v frame_derivative_formula => ?_
    have h : ((to_fin_conversion v a + to_fin_conversion v b + to_fin_conversion v (a + b) : ℕ) : ℝ) ≤ ((m v + 3 * min (to_fin_conversion v a) (to_fin_conversion v (a + b)) : ℕ) : ℝ) := by
      exact_mod_cast (v_le_bound_expr v frame_derivative_formula).1
    have h' := mul_le_mul_of_nonneg_right h (height_one_nonneg v)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
    calc _ = ((to_fin_conversion v a : ℝ) + to_fin_conversion v b + to_fin_conversion v (a + b)) * top_val v := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [sum_base_change]
    linarith
  ·
    have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) = v.intValuation a / v.intValuation (a + b) ∧
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) = v.intValuation b / v.intValuation (a + b) := by
      intro v
      have e : (a : F) / ((a + b : 𝓞 F) : F) - 1 = ((-b : 𝓞 F) : F) / ((a + b : 𝓞 F) : F) := by
        rw [div_sub_one hcF]
        congr 1
        push_cast
        ring
      rw [e, map_div₀, map_div₀]
      refine ⟨?_, ?_⟩ <;>
        simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
    have h_contradiction_3 : ∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ S := by
      intro v frame_derivative_formula
      by_contra h_mem_set_6
      have h := mt (hS v).2 h_mem_set_6
      have h3 : a + b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
      have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
      have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
      rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
      obtain ⟨e1, e2⟩ := hvx v
      rw [e1, e2, h1, h2, h3, div_one] at frame_derivative_formula
      simp at frame_derivative_formula
    have hpos : ∀ v ∈ S, 1 ≤ m v → (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) := by
      intro v frame_derivative_formula hm
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨e1, e2⟩ := hvx v
      have h_s_c_ne_zero : v.intValuation (a + b) ≠ 0 := v.intValuation_ne_zero _ hc
      rw [e1, div_eq_one_iff_eq h_s_c_ne_zero, v.intValuation_eq_exp_neg_multiplicity ha,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h1
      rw [e2, div_eq_one_iff_eq h_s_c_ne_zero, v.intValuation_eq_exp_neg_multiplicity hb,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h2
      have := (v_le_bound_expr v frame_derivative_formula).2.2 (by unfold to_fin_conversion; omega) (by unfold to_fin_conversion; omega)
      omega
    have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}.Finite :=
      S.finite_toSet.subset fun v frame_derivative_formula => h_contradiction_3 v frame_derivative_formula
    have h_normalized_height : d * diophantine_approximation_height_bounds.normalized_varying_places_height ((a : F) / ((a + b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      unfold diophantine_approximation_height_bounds.normalized_varying_places_height
      rw [← hd, mul_comm, div_mul_cancel₀ _ finrank_pos_3.ne']
      rfl
    rw [h_normalized_height, finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc ∑ v ∈ S, ((min (m v) 1 : ℕ) : ℝ) * top_val v ≤ ∑ v ∈ S.filter (fun v => 1 ≤ m v), top_val v := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rw [Nat.min_eq_right h]; simp
          · have h0 : m v = 0 := by omega
            simp [h0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v frame_derivative_formula => by
            rw [Finset.mem_filter] at frame_derivative_formula
            rw [Set.Finite.mem_toFinset]
            exact hpos v frame_derivative_formula.1 frame_derivative_formula.2) (fun v _ _ => height_one_nonneg v)
  ·
    classical
    have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := by
      intro h
      have hN := NumberField.absNorm_differentIdeal F (𝓞 F)
      rw [h, Ideal.absNorm_bot] at hN
      exact NumberField.discr_ne_zero F (Int.natAbs_eq_zero.mp hN.symm)
    have hT := Ideal.finite_factors (I := differentIdeal ℤ (𝓞 F)) hD
    have h_sum_eq_20 := log_abs_norm_sum_formula hD (S ∪ hT.toFinset)
      (fun v frame_derivative_formula => Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact frame_derivative_formula))
    calc ∑ v ∈ S, (different_multiplicity v : ℝ) * top_val v ≤ ∑ v ∈ S ∪ hT.toFinset, (different_multiplicity v : ℝ) * top_val v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (height_one_nonneg v))
      _ = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := h_sum_eq_20
      _ = d * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
          rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
          unfold normalized_log_discriminant_algebraic_number_theory_minkowski
          rw [← hd, mul_comm, div_mul_cancel₀ _ finrank_pos_3.ne']

end bounded_height_framework.Flat.paired_orthogonality
