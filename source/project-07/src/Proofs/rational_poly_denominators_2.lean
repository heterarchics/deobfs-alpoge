import Proofs.polar_sector_bijections

noncomputable section
namespace bounded_height_framework.valid_construction.sector_bijection_conjectures
open MvPolynomial Filter Topology bounded_height_framework.valid_construction.hilbert_irreducibility_main bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
open scoped Polynomial

namespace polynomial_periodicity_and_sign

abbrev integer_subring_of_rat : Subring ℚ := (Int.castRingHom ℚ).range

theorem aeval_X_implies_eval_identity {f : lie_adjoint_and_bilinear_forms} {p q : ℚ[X]} (h : aeval ![p, q] f = Polynomial.X) (r : ℚ) :
    ev f (p.eval r, q.eval r) = r := by
  have h2 := congrArg (Polynomial.eval r) h
  rw [aeval_def, polynomial_eval_eval₂, Polynomial.eval_X] at h2
  have e1 : (Polynomial.evalRingHom r).comp (algebraMap ℚ ℚ[X]) = RingHom.id ℚ :=
    RingHom.ext_rat _ _
  have e2 : (fun s => Polynomial.eval r (![p, q] s)) = ![p.eval r, q.eval r] := by
    funext i
    fin_cases i <;> rfl
  rw [e1, e2] at h2
  exact h2

def product_coeff_denominators (p : ℚ[X]) : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).den

theorem product_coeff_denominators_positive (p : ℚ[X]) : 0 < product_coeff_denominators p :=
  Finset.prod_pos fun i _ => (p.coeff i).den_pos

theorem coeff_den_divides_product_polynomial_periodicity_and_sign (p : ℚ[X]) (i : ℕ) : (p.coeff i).den ∣ product_coeff_denominators p := by
  by_cases hi : i < p.natDegree + 1
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem eval_shift_in_integer_subring (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval ((n : ℚ) + D) - p.eval (n : ℚ) ∈ integer_subring_of_rat := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Subring.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ : (D : ℤ) ∣ ((n : ℤ) + D) ^ i - (n : ℤ) ^ i := by
    simpa using sub_dvd_pow_sub_pow ((n : ℤ) + D) (n : ℤ) i
  obtain ⟨e, he⟩ := hD i
  have hm' : ((n : ℚ) + D) ^ i - (n : ℚ) ^ i = (D : ℚ) * m := by exact_mod_cast hm
  refine ⟨(p.coeff i).num * e * m, ?_⟩
  rw [← mul_sub, hm', he]
  simp only [eq_intCast, Int.cast_mul, Nat.cast_mul]
  rw [← Rat.mul_den_eq_num]
  push_cast
  ring

theorem eval_periodic_mod_denominator (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval (n : ℚ) ∈ integer_subring_of_rat ↔ p.eval ((n : ℚ) + D) ∈ integer_subring_of_rat := by
  have h := eval_shift_in_integer_subring p D hD n
  rw [← sub_add_cancel (p.eval ((n : ℚ) + D)) (p.eval (n : ℚ)), add_mem_cancel_left h]

theorem real_poly_eventual_sign (p : ℝ[X]) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℝ)) ∨ ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) < 0 := by
  by_cases total_coeff_degree : 0 < p.degree
  · rcases le_or_gt 0 p.leadingCoeff with hc | hc
    · left
      exact ((Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p total_coeff_degree hc).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 0)
    · right
      exact ((Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p total_coeff_degree hc.le).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_lt_atBot 0)
  · rw [Polynomial.eq_C_of_degree_le_zero (not_lt.mp total_coeff_degree)]
    simp only [Polynomial.eval_C]
    rcases le_or_gt 0 (p.coeff 0) with hc | hc
    · exact Or.inl (Eventually.of_forall fun _ => hc)
    · exact Or.inr (Eventually.of_forall fun _ => hc)

theorem eventually_periodic_predicate {Q : ℕ → Prop}
    (h : (∀ᶠ n in atTop, Q n) ∨ ∀ᶠ n in atTop, ¬ Q n) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (Q n ↔ Q (n + D)) := by
  have hs : ∀ {P : ℕ → Prop}, (∀ᶠ n in atTop, P n) → ∀ᶠ n in atTop, P (n + D) :=
    fun h => (tendsto_add_atTop_nat D).eventually h
  rcases h with h | h
  · filter_upwards [h, hs h] with n h1 h2
    exact iff_of_true h1 h2
  · filter_upwards [h, hs h] with n h1 h2
    exact iff_of_false h1 h2

theorem rat_poly_eval_cast_commute (p : ℚ[X]) (x : ℚ) :
    (p.map (Rat.castHom ℝ)).eval (x : ℝ) = ((p.eval x : ℚ) : ℝ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (Rat.castHom ℝ) x

theorem mem_region_iff_nonneg_evals (α : ℝ) (l : ℚ[X] × ℚ[X]) (x : ℚ) :
    (l.1.eval x, l.2.eval x) ∈ rational_line_region α ↔
      0 ≤ (l.2.map (Rat.castHom ℝ)).eval (x : ℝ) ∧
        0 ≤ (Polynomial.C α * l.1.map (Rat.castHom ℝ) - l.2.map (Rat.castHom ℝ)).eval (x : ℝ) := by
  simp only [rational_line_region, Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, rat_poly_eval_cast_commute, sub_nonneg, Rat.cast_nonneg]

theorem pair_eval_eventually_in_or_out (p : linear_sector_transform) (l : ℚ[X] × ℚ[X]) :
    (∀ᶠ n : ℕ in atTop, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ p.set) ∨
      ∀ᶠ n : ℕ in atTop, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∉ p.set := by
  have key : ∀ n : ℕ, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ p.set ↔
      0 ≤ ((Polynomial.C (p.c : ℚ) * l.1 + Polynomial.C (p.d : ℚ) * l.2).map
          (Rat.castHom ℝ)).eval (n : ℝ) ∧
        0 ≤ (Polynomial.C p.α * (Polynomial.C (p.a : ℚ) * l.1 + Polynomial.C (p.b : ℚ) * l.2).map
          (Rat.castHom ℝ) - (Polynomial.C (p.c : ℚ) * l.1 + Polynomial.C (p.d : ℚ) * l.2).map
          (Rat.castHom ℝ)).eval (n : ℝ) := fun n => by
    have h := mem_region_iff_nonneg_evals p.α (Polynomial.C (p.a : ℚ) * l.1 + Polynomial.C (p.b : ℚ) * l.2,
      Polynomial.C (p.c : ℚ) * l.1 + Polynomial.C (p.d : ℚ) * l.2) (n : ℚ)
    rw [Rat.cast_natCast] at h
    rw [← h]
    simp only [linear_sector_transform.set, Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
  rcases real_poly_eventual_sign ((Polynomial.C (p.c : ℚ) * l.1 + Polynomial.C (p.d : ℚ) * l.2).map
      (Rat.castHom ℝ)) with h1 | h1
  · rcases real_poly_eventual_sign (Polynomial.C p.α * (Polynomial.C (p.a : ℚ) * l.1 +
        Polynomial.C (p.b : ℚ) * l.2).map (Rat.castHom ℝ) - (Polynomial.C (p.c : ℚ) * l.1 +
        Polynomial.C (p.d : ℚ) * l.2).map (Rat.castHom ℝ)) with h2 | h2
    · exact Or.inl (by filter_upwards [h1, h2] with n a b using (key n).2 ⟨a, b⟩)
    · exact Or.inr (by filter_upwards [h2] with n b using fun h => (not_le.2 b) ((key n).1 h).2)
  · exact Or.inr (by filter_upwards [h1] with n a using fun h => (not_le.2 a) ((key n).1 h).1)

theorem list_of_sets_eventually_in_or_out (P : List linear_sector_transform) (l : ℚ[X] × ℚ[X]) :
    (∀ᶠ n : ℕ in atTop, ∃ p ∈ P, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ p.set) ∨
      ∀ᶠ n : ℕ in atTop, ¬ ∃ p ∈ P, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ p.set := by
  induction P with
  | nil => exact Or.inr (Eventually.of_forall fun _ => by simp)
  | cons p P ih =>
    rcases pair_eval_eventually_in_or_out p l with h | h
    · exact Or.inl (by filter_upwards [h] with n hn using ⟨p, List.mem_cons_self, hn⟩)
    rcases ih with h' | h'
    · exact Or.inl (by
        filter_upwards [h'] with n ⟨q, hq, hn⟩ using ⟨q, List.mem_cons_of_mem _ hq, hn⟩)
    · refine Or.inr ?_
      filter_upwards [h, h'] with n hn hn'
      rintro ⟨q, hq, ext_implies_cohomological_dimension_growth_bound⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hn ext_implies_cohomological_dimension_growth_bound
      · exact hn' ⟨q, hq, ext_implies_cohomological_dimension_growth_bound⟩

theorem structured_set_eventually_in_or_out {S : Set (ℚ × ℚ)} (hS : good_set_existence S) (l : ℚ[X] × ℚ[X]) :
    (∀ᶠ n : ℕ in atTop, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ S) ∨
      ∀ᶠ n : ℕ in atTop, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∉ S := by
  obtain ⟨P, -, hP⟩ := hS
  simp only [hP]
  exact list_of_sets_eventually_in_or_out P l

def witnessed_by_polynomial_pair (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)) (L : Finset (ℚ[X] × ℚ[X])) (n : ℕ) : Prop :=
  ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

theorem witnessed_iff_eval_in_set {f : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} {L : Finset (ℚ[X] × ℚ[X])}
    (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) (x : ℚ) (n : ℕ) (hx : x = n) :
    witnessed_by_polynomial_pair f S L n ↔ ∃ l ∈ L, l.1.eval x ∈ integer_subring_of_rat ∧ l.2.eval x ∈ integer_subring_of_rat ∧
      (l.1.eval x, l.2.eval x) ∈ S := by
  subst hx
  constructor
  · rintro ⟨l, hl, z, h_witness_2, -, hz⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hz
    exact ⟨l, hl, ⟨z.1, by simp [h1]⟩, ⟨z.2, by simp [h2]⟩, hz ▸ h_witness_2⟩
  · rintro ⟨l, hl, ⟨a, ha⟩, ⟨b, hb⟩, hS⟩
    simp only [eq_intCast] at ha hb
    refine ⟨l, hl, (a, b), by simpa [ha, hb] using hS, ?_, by simp [ha, hb]⟩
    have := aeval_X_implies_eval_identity (hL l hl) (n : ℚ)
    rw [← ha, ← hb] at this
    exact this

theorem witnessed_periodic {f : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} (hS : good_set_existence S) {L : Finset (ℚ[X] × ℚ[X])}
    (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) :
    ∃ D n₁ : ℕ, 0 < D ∧ ∀ n, n₁ ≤ n → ∀ k : ℕ, (witnessed_by_polynomial_pair f S L n ↔ witnessed_by_polynomial_pair f S L (n + k * D)) := by
  let D := ∏ l ∈ L, (product_coeff_denominators l.1 * product_coeff_denominators l.2)
  have hD : 0 < D := Finset.prod_pos fun l _ => Nat.mul_pos (product_coeff_denominators_positive _) (product_coeff_denominators_positive _)
  have h_nonvanishing_div : ∀ l ∈ L, ∀ i, (l.1.coeff i).den ∣ D := fun l hl i =>
    (coeff_den_divides_product_polynomial_periodicity_and_sign l.1 i).trans ((Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have h_dvd_card : ∀ l ∈ L, ∀ i, (l.2.coeff i).den ∣ D := fun l hl i =>
    (coeff_den_divides_product_polynomial_periodicity_and_sign l.2 i).trans ((Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ n : ℕ in atTop, ∀ l ∈ L, ((l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ S ↔
      (l.1.eval ((n : ℚ) + D), l.2.eval ((n : ℚ) + D)) ∈ S) := by
    rw [eventually_all_finset]
    intro l _
    filter_upwards [eventually_periodic_predicate (structured_set_eventually_in_or_out hS l) D] with n h
    push_cast at h
    exact h
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨D, n₁, hD, fun n hn k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih]
    have hnk : n₁ ≤ n + k * D := le_trans hn (Nat.le_add_right _ _)
    rw [witnessed_iff_eval_in_set hL _ _ rfl, witnessed_iff_eval_in_set hL (((n + k * D : ℕ) : ℚ) + D) (n + (k + 1) * D)
      (by push_cast; ring)]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [eval_periodic_mod_denominator l.1 D (h_nonvanishing_div l hl), eval_periodic_mod_denominator l.2 D (h_dvd_card l hl), hn₁ _ hnk l hl]

open Classical in
theorem exceptional_count_bound {f H : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} {δ C C' : ℝ} {L : Finset (ℚ[X] × ℚ[X])}
    (hSp : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N ^ (1 - δ))
    (h_exists_8 : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ, (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ,
      val H z = 0 ∧ val f z = r ∧ ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) →
      (T.card : ℝ) ≤ C' * N ^ (1 / 2 : ℝ))
    (cubic_diophantine_bound_for_helper_fn : ∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n)
    (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.range (N + 1)).filter fun n => ¬ witnessed_by_polynomial_pair f S L n).card : ℝ) ≤
      C * (N : ℝ) ^ (1 - δ) + C' * (N : ℝ) ^ (1 / 2 : ℝ) := by
  choose z h_witness_2 hzf using cubic_diophantine_bound_for_helper_fn
  set M := (Finset.range (N + 1)).filter fun n => ¬ witnessed_by_polynomial_pair f S L n with hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : ∀ n ∈ M, |((val f (z n) : ℚ) : ℝ)| ≤ N := fun n hn => by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    rw [hzf n, Rat.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.lt_succ_iff.mp h
  have hA : ((M.filter fun n => ¬ val H (z n) = 0).card : ℝ) ≤ C * (N : ℝ) ^ (1 - δ) := by
    have hinj : Set.InjOn z (M.filter fun n => ¬ val H (z n) = 0) := fun a _ b _ hab => by
      have h := (hzf a).symm.trans ((congrArg (val f) hab).trans (hzf b))
      exact_mod_cast h
    rw [← Finset.card_image_of_injOn hinj]
    refine hSp N hN' _ fun w hw => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hm_root, hH⟩ := Finset.mem_filter.mp hn
    exact ⟨h_witness_2 n, hH, hle n hm_root⟩
  have hB : ((M.filter fun n => val H (z n) = 0).card : ℝ) ≤ C' * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have e := Finset.card_image_of_injective (M.filter fun n => val H (z n) = 0)
      (Nat.cast_injective (R := ℚ))
    rw [← e]
    refine h_exists_8 N hN' _ fun r hr => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hm_root, hH⟩ := Finset.mem_filter.mp hn
    refine ⟨?_, z n, hH, hzf n, fun l hl heq =>
      (Finset.mem_filter.mp hm_root).2 ⟨l, hl, z n, h_witness_2 n, hzf n, heq⟩⟩
    simpa [hzf n] using hle n hm_root
  have e := Finset.card_filter_add_card_filter_not (s := M) (fun n => val H (z n) = 0)
  rw [← e]
  push_cast
  linarith

theorem power_sum_dominated_by_linear (C C' δ P : ℝ) (hδ : 0 < δ) (hP : 0 < P) : ∃ x₀ : ℝ, ∀ N : ℝ, x₀ ≤ N →
    1 ≤ N → C * N ^ (1 - δ) + C' * N ^ (1 / 2 : ℝ) < N / P := by
  have ht : Tendsto (fun x : ℝ => |C| * x ^ (-δ) + |C'| * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hδ).const_mul |C|).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |C'|)
    simpa using h
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (inv_pos.mpr hP)))
  refine ⟨x₀, fun N hN h1 => ?_⟩
  have h_pos_n : 0 < N := by linarith
  have e1 : N ^ (1 - δ) = N * N ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add h_pos_n, Real.rpow_one]
  have e2 : N ^ (1 / 2 : ℝ) = N * N ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' h_pos_n.le (by norm_num)]
    norm_num
  calc C * N ^ (1 - δ) + C' * N ^ (1 / 2 : ℝ)
      ≤ |C| * N ^ (1 - δ) + |C'| * N ^ (1 / 2 : ℝ) := by
        gcongr <;> exact le_abs_self _
    _ = N * (|C| * N ^ (-δ) + |C'| * N ^ (-(1 / 2 : ℝ))) := by rw [e1, e2]; ring
    _ < N * P⁻¹ := mul_lt_mul_of_pos_left (hx₀ N hN) h_pos_n
    _ = N / P := (div_eq_mul_inv N P).symm

end polynomial_periodicity_and_sign

open polynomial_periodicity_and_sign in
theorem conjecture_a_implies_b_main : conjecture_a_implies_b_sector_bijection_conjectures := by
  classical
  intro h_exists_8 f S hS hP hSp
  have cubic_diophantine_bound_for_helper_fn : ∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n := fun n => by
    obtain ⟨z, hz, h_z_eq_neg_sum⟩ := hP.surjOn ⟨n, rfl⟩
    exact ⟨z, hz, h_z_eq_neg_sum⟩
  obtain ⟨H, δ, C, hH, hδ, h_last_3⟩ := hSp
  obtain ⟨L, C', hL, bound_constant⟩ := h_exists_8 f H hH
  obtain ⟨D, n₁, hD, hper⟩ := witnessed_periodic hS hL
  refine ⟨L, ?_⟩
  by_contra kernel_nonzero
  obtain ⟨m, hm, h_ultrafilter_empty⟩ : ∃ m, n₁ + 1 ≤ m ∧ ¬ witnessed_by_polynomial_pair f S L m := by
    by_contra h
    exact kernel_nonzero ⟨n₁ + 1, fun n hn => by_contra fun h' => h ⟨n, hn, h'⟩⟩
  obtain ⟨x₀, hx₀⟩ := power_sum_dominated_by_linear C C' δ ((m : ℝ) + D) hδ (by positivity)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈x₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, h_cast_left⟩ : ∃ N : ℕ, N = m + k * D := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hbound := exceptional_count_bound h_last_3 bound_constant cubic_diophantine_bound_for_helper_fn N hN1
  have hcard : k + 1 ≤ ((Finset.range (N + 1)).filter fun n => ¬ witnessed_by_polynomial_pair f S L n).card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.range (k + 1))
      (t := (Finset.range (N + 1)).filter fun n => ¬ witnessed_by_polynomial_pair f S L n) (fun j => m + j * D)
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ?_, fun h => h_ultrafilter_empty ((hper m (by omega) j).mpr h)⟩
        have : j * D ≤ k * D := Nat.mul_le_mul_right _ (by omega)
        change m + j * D < N + 1
        omega)
      (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hD (by simpa using hab))
    simpa using h
  have ideal_restriction_norm_bound : (N : ℝ) / ((m : ℝ) + D) ≤ k + 1 := by
    rw [div_le_iff₀ (by positivity), h_cast_left]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m),
      (Nat.cast_nonneg (α := ℝ) D)]
  have hx : x₀ ≤ N := by
    have h1 : x₀ ≤ k := hk ▸ Nat.le_ceil x₀
    have h2 : k ≤ N := by
      rw [h_cast_left]
      exact le_add_left (Nat.le_mul_of_pos_right k hD)
    exact h1.trans (by exact_mod_cast h2)
  have h_j_bound_2 := hx₀ N hx (by exact_mod_cast hN1)
  have h_antidiag_card_bound :
      ((k : ℝ) + 1) ≤ (((Finset.range (N + 1)).filter fun n => ¬ witnessed_by_polynomial_pair f S L n).card : ℝ) := by
    exact_mod_cast hcard
  linarith

end bounded_height_framework.valid_construction.sector_bijection_conjectures
