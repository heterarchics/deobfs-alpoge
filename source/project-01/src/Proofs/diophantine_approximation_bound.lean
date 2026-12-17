import Proofs.diophantine_submodule_bounds
import Proofs.approximability_algebraic_ops
import Proofs.matrix_diophantine_approximation

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator.Z
open Matrix Finset
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem bounded_matrix_integer_clearing {R₀ : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : Fintype.card ι ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧ ∀ (r : ℕ) (b b' : Fin r → Matrix ι ι ℤ) (x : ℝ), r ≤ Fintype.card (ι × ι) → 2 ≤ x →
    (∀ k i j, |(b k i j : ℝ)| ≤ x) → (∀ k i j, |(b' k i j : ℝ)| ≤ x) →
    (∀ y, frobenius_endomorphism_exists b (Fintype.linearCombination ℤ b' y) = 0 → y = 0) →
    ∃ (D : ℤ) (F : (Fin r → ℤ) →ₗ[ℤ] Fin r → ℤ), D ≠ 0 ∧ |(D : ℝ)| ≤ x ^ c ∧
      (∀ y, frobenius_endomorphism_exists b (Fintype.linearCombination ℤ b' (F y)) = D • y) ∧ ∀ p q i j,
      |((D • single p q 1 - Fintype.linearCombination ℤ b' (F (frobenius_endomorphism_exists b (single p q 1))) :
        Matrix ι ι ℤ) i j : ℝ)| ≤ x ^ c := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (ι × ι) = m := ⟨_, rfl⟩
  obtain ⟨k, eval2_hom_from_base, hk⟩ : ∃ k : ℕ, k = m.factorial ∧ (m.factorial : ℝ) < 2 ^ k := ⟨_, rfl, approximation_growth_bounds.nat_lt_two_pow_approximation_growth_bounds le_rfl⟩
  refine ⟨k + (k + (k + 2) * m + 1) + 1, approximation_growth_bounds.le_one_of_le_enum hR (by rw [eval2_hom_from_base, ← hm, Fintype.card_prod]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default),
    fun r b b' x hr hx hb hb' h => ?_⟩
  clear eval2_hom_from_base hκ hR
  rw [hm] at hr
  have x1 := one_le_two.trans hx
  have nat_index_eq := hk.le.trans (pow_le_pow_left₀ zero_le_two hx k)
  have pair_two_eq_add := (Nat.cast_le.2 m.self_le_factorial).trans nat_index_eq
  let G : Matrix (Fin r) (Fin r) ℤ := of fun i j => (b i * b' j).trace
  have e : ∀ y, frobenius_endomorphism_exists b (Fintype.linearCombination ℤ b' y) = G *ᵥ y := fun y => funext fun i => by
    rw [Fintype.linearCombination_apply, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul, mul_comm]; rfl
  have tb : ∀ k' (w : Matrix ι ι ℤ), (∀ i j, |(w i j : ℝ)| ≤ x) → |((b k' * w).trace : ℝ)| ≤ x ^ (k + 2) :=
    fun k' w hw => by
      have := dot_product_bound_matrix_diophantine_approximation (fun p : ι × ι => hb k' p.1 p.2) fun p : ι × ι => hw p.2 p.1
      rw [Fintype.sum_prod_type, hm] at this
      exact this.trans (by rw [pow_add, sq]; gcongr)
  have fourier_transform_sum_b_identity : ∀ A : Matrix (Fin r) (Fin r) ℤ, (∀ i j, |(A i j : ℝ)| ≤ x ^ (k + 2)) →
      |(A.det : ℝ)| ≤ x ^ (k + (k + 2) * m) := fun A hA => by
    rw [Int.cast_det]
    refine (det_le (abv := AbsoluteValue.abs) hA).trans ?_
    rw [Fintype.card_fin, nsmul_eq_mul, pow_add _ k (_ * _), pow_mul]
    exact mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le hr)).trans nat_index_eq)
      (pow_le_pow_right₀ (one_le_pow₀ x1) hr) (by positivity) (by positivity)
  have d1 := fourier_transform_sum_b_identity G fun i j => tb i _ (hb' j)
  refine ⟨G.det, cramer G, fun h0 => (exists_mulVec_eq_zero_iff.2 h0).elim fun y hy =>
    hy.1 (h y ((e y).trans hy.2)), d1.trans (pow_le_pow_right₀ x1 (by omega)),
    fun y => (e _).trans (mulVec_cramer G y), fun p q i j => ?_⟩
  have s1 : ∀ i j, |((single p q 1 : Matrix ι ι ℤ) i j : ℝ)| ≤ 1 := fun i j => by
    rw [single_apply]; split_ifs <;> simp
  have d2 := dot_product_bound_matrix_diophantine_approximation (fun l => fourier_transform_sum_b_identity (G.updateCol l (frobenius_endomorphism_exists b (single p q 1))) fun i j => by
    rw [updateCol_apply]
    split_ifs
    exacts [tb i _ fun i j => (s1 i j).trans x1, tb i _ (hb' j)]) fun l => hb' l i j
  rw [Matrix.sub_apply, Int.cast_sub, Fintype.linearCombination_apply, Matrix.sum_apply, pow_succ]
  refine (abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity)))
  rw [mul_two, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (s1 i j)).trans
    (d1.trans (pow_le_pow_right₀ x1 (by omega)))) (d2.trans ?_)
  rw [pow_add _ k (_ + 1), pow_succ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hr).trans pair_two_eq_add) (by positivity)

theorem submodule_diophantine_bound_matrix_diophantine_approximation : submodule_diophantine_bound_bilinear_form_shift_operator := fun ι _ _ R₀ hR hκ => by
  obtain ⟨c, box_power, H⟩ := bounded_matrix_integer_clearing hR hκ
  refine ⟨c, box_power, fun U X hX h => ?_⟩
  obtain ⟨f, f1, f2, pair_three_eq_not⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {x | x ∈ (U : Set (Matrix ι ι ℚ)) ∧ ∃ z : Matrix ι ι ℤ, x = int_matrix_to_rat_bilinear_form_shift_operator z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
  choose m b e hb using f1
  rw [choice_admissibility, ← f2] at h
  have hr := pair_three_eq_not.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_matrix, Module.finrank_self, mul_one, ← Fintype.card_prod] at hr
  replace hb := fun k i j => (hb k i j).trans (le_add_of_nonneg_right zero_le_two)
  have nat_index_eq : ∀ w, int_matrix_to_rat_bilinear_form_shift_operator w ∈ via_tendsto (U : Set (Matrix ι ι ℚ)) ↔ frobenius_endomorphism_exists b w = 0 := fun w =>
    have : ∀ i, (int_matrix_to_rat_bilinear_form_shift_operator w * f i).trace = 0 ↔ frobenius_endomorphism_exists b w i = 0 := fun i => by
      rw [e, trace_int_cast_mul_commutes, Int.cast_eq_zero, trace_mul_comm]; rfl
    ⟨fun h => funext fun i => (this i).1 (h _ (m i)), fun h' y hy => trace_zero_on_span
      (Set.forall_mem_range.2 fun i => (this i).2 (congrFun h' i)) (h hy)⟩
  have pair_two_eq_add : ∀ y, int_matrix_to_rat_bilinear_form_shift_operator (Fintype.linearCombination ℤ b y) = ∑ i, (y i : ℚ) • f i := fun y => by
    change zeta_eval_triple _ = _
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, e, Int.cast_smul_eq_zsmul]
    rfl
  have pair_three_eq_mul : ∀ y, int_matrix_to_rat_bilinear_form_shift_operator (Fintype.linearCombination ℤ b y) ∈ U := fun y =>
    pair_two_eq_add y ▸ U.sum_mem fun i _ => U.smul_mem _ (m i)
  have pair_four_eq_neg : ∀ y, int_matrix_to_rat_bilinear_form_shift_operator (Fintype.linearCombination ℤ b y) = 0 → y = 0 := fun y h => funext fun i =>
    Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 pair_three_eq_not _ ((pair_two_eq_add y).symm.trans h) i)
  refine ⟨fun x hx => ?_, fun nd => ?_⟩
  · obtain ⟨D, F, norm_quotient_bound, -, h1, h2⟩ := H _ b (fun k => (b k)ᵀ) _ hr (le_add_of_nonneg_left hX) hb
      (fun k i j => hb k j i) fun y h => pair_four_eq_neg y (trace_conjTranspose_mul_self_eq_zero_iff.1 (by
        have := (nat_index_eq _).2 h _ (pair_three_eq_mul y)
        rwa [show Fintype.linearCombination ℤ (fun k => (b k)ᵀ) y = (Fintype.linearCombination ℤ b y)ᵀ by
          simp only [Fintype.linearCombination_apply, transpose_sum, transpose_smul]] at this))
    obtain ⟨s, z, s0, e⟩ := loc_scale x
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix ι ι ℤ →ₗ[ℤ] Matrix ι ι ℤ, ∀ w, Φ w =
        D • w - Fintype.linearCombination ℤ (fun k => (b k)ᵀ) (F (frobenius_endomorphism_exists b w)) :=
      ⟨D • LinearMap.id - Fintype.linearCombination ℤ (fun k => (b k)ᵀ) ∘ₗ F ∘ₗ frobenius_endomorphism_exists b, fun _ => rfl⟩
    have : zeta_eval_triple (Φ z) = (D : ℚ) • (s : ℚ) • x := by
      rw [hΦ, (nat_index_eq z).1 fun y hy => by rw [e, smul_mul_assoc, trace_smul, hx y hy, smul_zero], map_zero,
        map_zero, sub_zero, map_smul, ← e, Int.cast_smul_eq_zsmul]
      rfl
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ s0, ← Submodule.smul_mem_iff _
      (show (D : ℚ) ≠ 0 from Int.cast_ne_zero.2 norm_quotient_bound), ← this, ← sum_singleton_support z, map_sum, map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul, map_smul]
    refine zsmul_mem (Submodule.subset_span ?_) _
    exact ⟨(nat_index_eq (Φ _)).2 (by rw [hΦ, map_sub, h1, map_smul, sub_self]), Φ _, rfl, by
      rw [hΦ]; exact h2 q.1 q.2⟩
  · obtain ⟨D, F, norm_quotient_bound, h0, h1, -⟩ := H _ b b _ hr (le_add_of_nonneg_left hX) hb hb fun y h =>
      pair_four_eq_neg y (nd _ (pair_three_eq_mul y) ((nat_index_eq _).2 h))
    refine ⟨D.natAbs, ⟨Int.natAbs_pos.2 norm_quotient_bound, fun A => ⟨_, pair_three_eq_mul (F (frobenius_endomorphism_exists b (D.sign • A))), ?_⟩⟩, by
      rwa [Nat.cast_natAbs, Int.cast_abs]⟩
    have := (nat_index_eq (D • D.sign • A - Fintype.linearCombination ℤ b (F (frobenius_endomorphism_exists b (D.sign • A))))).2 (by
      rw [map_sub, h1, map_smul _ D, sub_self])
    change zeta_eval_triple _ ∈ _ at this
    rwa [map_sub, smul_smul, Int.mul_sign_self, map_smul, ← Int.cast_smul_eq_zsmul ℚ,
      Int.cast_natCast] at this

theorem submodule_operations_diophantine_bound_matrix_diophantine_approximation (r : good_pair_condition_algebraic_independence_heights_3) : submodule_operations_bound := fun ι _ _ R₀ hR hκ => by
  obtain ⟨c, box_power, H⟩ := submodule_diophantine_bound_matrix_diophantine_approximation ι R₀ hR hκ
  obtain ⟨k, eval2_hom_from_base, hk⟩ : ∃ k : ℕ, k = Fintype.card ι * 2 ∧ (Fintype.card ι * 2 : ℝ) < 2 ^ k :=
    ⟨_, rfl, approximation_growth_bounds.nat_lt_two_pow_approximation_growth_bounds (by push_cast; rfl)⟩
  have equiv_fin_to_finsupp : ∀ (U : Set (Matrix ι ι ℚ)) X Y, X ≤ Y → choice_admissibility U X → choice_admissibility U Y := fun U X Y h s x hx =>
    Submodule.span_mono (by
      rintro _ ⟨h1, z, h2, h3⟩; exact ⟨h1, z, h2, fun i j => (h3 i j).trans h⟩) (s hx)
  refine ⟨(k + (c + 1) + 2) * c, approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 1) hR (by rw [eval2_hom_from_base]; have := approximation_growth_bounds.T_lower_bound_via_x 1 hκ; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default), fun X hX => ?_⟩
  clear eval2_hom_from_base box_power hκ hR
  have C0prime_lower_bound : 2 ≤ X + 2 := le_add_of_nonneg_left hX
  have x1 := one_le_two.trans C0prime_lower_bound
  have ker : ∀ (S : Set (Matrix ι ι ℤ)) (W : Set (Matrix ι ι ℚ)),
      (∀ z ∈ S, ∀ i j, |(z i j : ℝ)| ≤ (X + 2) ^ (k + (c + 1))) →
      (∀ x, x ∈ W ↔ ∀ z ∈ S, (x * int_matrix_to_rat_bilinear_form_shift_operator z).trace = 0) → choice_admissibility W ((X + 2) ^ ((k + (c + 1) + 2) * c)) :=
    fun S W h1 h2 => by
      convert equiv_fin_to_finsupp _ _ _ (up C0prime_lower_bound (by positivity) le_rfl c) (H (Submodule.span ℚ (int_matrix_to_rat_bilinear_form_shift_operator '' S)) _ (by positivity)
        (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
          ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, h1 z hz⟩))).1 using 1
      exact Set.ext fun x => (h2 x).trans ⟨fun h y hy => trace_zero_on_span (Set.forall_mem_image.2 h) hy,
        fun h z hz => h _ (Submodule.subset_span ⟨z, hz, rfl⟩)⟩
  have two : ∀ {s t : ℤ}, |(s : ℝ)| ≤ Fintype.card ι * ((X + 2) * (X + 2) ^ c) →
      |(t : ℝ)| ≤ Fintype.card ι * ((X + 2) ^ c * (X + 2)) → |((s - t : ℤ) : ℝ)| ≤ (X + 2) ^ (k + (c + 1)) :=
    fun h1 h2 => by
      rw [Int.cast_sub, pow_add, pow_succ]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ zero_le_two C0prime_lower_bound k)) (by positivity))))
  let gen := fun (U : Set (Matrix ι ι ℚ)) (Y : ℝ) =>
    {z : Matrix ι ι ℤ | int_matrix_to_rat_bilinear_form_shift_operator z ∈ U ∧ ∀ i j, |(z i j : ℝ)| ≤ Y}
  have mem : ∀ U : Submodule ℚ (Matrix ι ι ℚ), choice_admissibility (U : Set (Matrix ι ι ℚ)) X → ∀ x, x ∈ U ↔
      ∀ z ∈ gen (via_tendsto U) ((X + 2) ^ c), (x * int_matrix_to_rat_bilinear_form_shift_operator z).trace = 0 := fun U s x =>
    ⟨fun h z hz => (trace_mul_comm _ _).trans (hz.1 x h), fun h => (r ι U).1.subset fun y hy => trace_zero_on_span (by
      rintro _ ⟨h1, z, rfl, h2⟩; exact h z ⟨h1, h2⟩) ((H U X hX s).1 hy)⟩
  have int_matrix_to_rat_integer_matrix_properties : ∀ a b c d : Matrix ι ι ℤ, int_matrix_to_rat_bilinear_form_shift_operator (a * b - c * d) = int_matrix_to_rat_bilinear_form_shift_operator a * int_matrix_to_rat_bilinear_form_shift_operator b - int_matrix_to_rat_bilinear_form_shift_operator c * int_matrix_to_rat_bilinear_form_shift_operator d := fun a b c d => by
    ext; simp [int_matrix_to_rat_bilinear_form_shift_operator, mul_apply]
  refine ⟨(equiv_fin_to_finsupp · X), fun E hE => ker (Set.range fun p : ι × ι => single p.2 p.1 1 * E -
    single p.1 p.2 (-1) * Eᵀ) _ (Set.forall_mem_range.2 fun p i j => ?_) fun x => ?_, fun U U' s s' =>
    ⟨SetLike.coe_subset_coe.2 (sup_le (fun x hx => Submodule.span_mono (fun _ h => ?_) (s hx))
      fun x hx => Submodule.span_mono (fun _ h => ?_) (s' hx)),
    ker (gen (via_tendsto U) ((X + 2) ^ c) ∪ gen (via_tendsto U') ((X + 2) ^ c)) _ (fun z hz i j =>
      (hz.elim (·.2 i j) (·.2 i j)).trans (pow_le_pow_right₀ x1 (by omega))) fun x =>
      (and_congr (mem U s x) (mem U' s' x)).trans forall₂_or_left.symm,
    ker (Set.image2 (fun y z => y * z - z * y) (gen U X) (gen (via_tendsto U') ((X + 2) ^ c))) _
      (Set.forall_mem_image2.2 fun y hy z hz i j => ?_) fun x => ?_⟩⟩
  · have s1 : ∀ (p q : ι) (t : ℤ), |(t : ℝ)| ≤ 1 → ∀ i j, |((single p q t : Matrix ι ι ℤ) i j : ℝ)| ≤ 1 :=
      fun p q t h i j => by rw [single_apply]; split_ifs <;> simp [h]
    have s2 : ∀ i j, |(E i j : ℝ)| ≤ 1 := fun i j => by exact_mod_cast hE.2 i j
    exact two (dot_product_bound_matrix_diophantine_approximation (fun l => (s1 _ _ _ (by simp) i l).trans x1) fun l => (s2 l j).trans (one_le_pow₀ x1))
      (dot_product_bound_matrix_diophantine_approximation (fun l => (s1 _ _ _ (by simp) i l).trans (one_le_pow₀ x1)) fun l => (s2 j l).trans x1)
  · rw [Set.forall_mem_range, Prod.forall]
    refine Matrix.ext_iff.symm.trans (forall₂_congr fun i j => Eq.congr ?_ rfl)
    have root_in_subfield : ∀ (i j : ι) (t : ℤ), int_matrix_to_rat_bilinear_form_shift_operator (single i j t) = single i j (t : ℚ) := fun i j t =>
      Matrix.map_single i j t (Int.castRingHom ℚ)
    rw [int_matrix_to_rat_integer_matrix_properties, root_in_subfield, root_in_subfield, trace_mul_comm, sub_mul, trace_sub, mul_assoc, mul_assoc, trace_single_mul,
      trace_single_mul, show int_matrix_to_rat_bilinear_form_shift_operator Eᵀ * x = (xᵀ * int_matrix_to_rat_bilinear_form_shift_operator E)ᵀ from (transpose_mul xᵀ _).symm, transpose_apply]
    simp [add_comm]
  · exact ⟨Submodule.mem_sup_left h.1, h.2⟩
  · exact ⟨Submodule.mem_sup_right h.1, h.2⟩
  · have := fun i j => (hy.2 i j).trans (le_add_of_nonneg_right zero_le_two)
    exact two (dot_product_bound_matrix_diophantine_approximation (this i) fun l => hz.2 l j) (dot_product_bound_matrix_diophantine_approximation (hz.2 i) fun l => this l j)
  · have : ∀ y z : Matrix ι ι ℤ, (x * int_matrix_to_rat_bilinear_form_shift_operator (y * z - z * y)).trace = ((x * int_matrix_to_rat_bilinear_form_shift_operator y - int_matrix_to_rat_bilinear_form_shift_operator y * x) * int_matrix_to_rat_bilinear_form_shift_operator z).trace :=
      fun y z => by
        rw [int_matrix_to_rat_integer_matrix_properties, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc (int_matrix_to_rat_bilinear_form_shift_operator y), trace_mul_comm (int_matrix_to_rat_bilinear_form_shift_operator y), mul_assoc,
          mul_assoc]
    simp only [Set.forall_mem_image2, this, ← mem U' s']
    exact ⟨fun h y hy => h _ hy.1, fun h y hy => (Submodule.span_le (p := U'.comap (LinearMap.mulLeft ℚ x -
      LinearMap.mulRight ℚ x))).2 (by rintro _ ⟨h1, z, rfl, h2⟩; exact h z ⟨h1, h2⟩) (s hy)⟩

end bilinear_form_shift_operator.Z
