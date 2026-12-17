import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace house_infinite_place_bounds

variable {F : Type} [Field F] [NumberField F]

theorem house_ge_one : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

theorem place_le_house_house_infinite_place_bounds (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h

theorem log_house_bound_house_infinite_place_bounds {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : log_house x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold log_house
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem log_abs_infinite_place_le_height_term (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ log_house x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold log_house
  exact Real.log_le_log hpos ((place_le_house_house_infinite_place_bounds w _).trans (le_max_right _ _))

theorem sum_mult_log_abs_eq_height (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = place_weight_place_norm_weight_bound x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold place_weight_place_norm_weight_bound
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem sum_multiplicities_eq_degree_house_infinite_place_bounds : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

omit [NumberField F] in
theorem multiplicity_at_least_one_house_infinite_place_bounds (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num

omit [NumberField F] in
theorem infinite_place_rational_nat (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end house_infinite_place_bounds

open house_infinite_place_bounds in
theorem minkowski_to_root_of_unity_implication : house_infinite_place_bounds := by
  classical
  intro h_finite_order_id h_intro_20 F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h_valuation_norm := (h_intro_20 F y y).2.2.2.2.2.1 hy
  have valuation_bound_submodule_2 : 0 ≤ place_weight_place_norm_weight_bound y := h_valuation_norm.1
  have h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system F := house_ge_one
  set g : InfinitePlace F → ℝ := fun w => (place_weight_place_norm_weight_bound y / finrank ℚ F - Real.log (w (y : F))) / r with def_g_def
  have place_log_norm_eq : ∀ w : InfinitePlace F, (r : ℝ) * g w = place_weight_place_norm_weight_bound y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [def_g_def]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w =
        ((w.mult : ℝ) * (place_weight_place_norm_weight_bound y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [def_g_def]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_multiplicities_eq_degree_house_infinite_place_bounds, sum_mult_log_abs_eq_height y hy]
    have : (finrank ℚ F : ℝ) * (place_weight_place_norm_weight_bound y / finrank ℚ F) = place_weight_place_norm_weight_bound y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (discr_log_bound_height_bound_monomial_system F + g w) = finrank ℚ F * discr_log_bound_height_bound_monomial_system F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (discr_log_bound_height_bound_monomial_system F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * discr_log_bound_height_bound_monomial_system F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, sum_multiplicities_eq_degree_house_infinite_place_bounds, hg, add_zero]
  have H_product_rule : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult =
        Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top]
    simp
  obtain ⟨ζ, -, zeta_nonneg, hζ⟩ := h_finite_order_id F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) H_product_rule
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast zeta_nonneg
  have log_zeta_bound : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ discr_log_bound_height_bound_monomial_system F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (discr_log_bound_height_bound_monomial_system F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [log_zeta_bound w])
  have hsplit : place_weight_place_norm_weight_bound ζ = finrank ℚ F * discr_log_bound_height_bound_monomial_system F +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (discr_log_bound_height_bound_monomial_system F + g w)) := by
    rw [← sum_mult_log_abs_eq_height ζ zeta_nonneg, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have h_log_card_bound_2 : place_weight_place_norm_weight_bound ζ ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have place_property : ∀ w : InfinitePlace F,
      ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (discr_log_bound_height_bound_monomial_system F + g w')) ≤
        Real.log (w (ζ : F)) - (discr_log_bound_height_bound_monomial_system F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (discr_log_bound_height_bound_monomial_system F + g w')) ≤ 0 :=
      Finset.sum_nonpos fun w' _ => hρ w'
    have hm := multiplicity_at_least_one_house_infinite_place_bounds w
    have hneg : Real.log (w (ζ : F)) - (discr_log_bound_height_bound_monomial_system F + g w) ≤ 0 := by linarith [log_zeta_bound w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (discr_log_bound_height_bound_monomial_system F + g w)) ≤ Real.log (w (ζ : F)) - (discr_log_bound_height_bound_monomial_system F + g w) := by
      nlinarith
    linarith
  have quadratic_form_real_part_nonnegativity : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 zeta_nonneg
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have h_norm_ne_zero : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 quadratic_form_real_part_nonnegativity
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ h_norm_ne_zero)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  have sieve_nonzero_cond : 0 ≤ log_house y - place_weight_place_norm_weight_bound y / finrank ℚ F := by
    have : place_weight_place_norm_weight_bound y / finrank ℚ F ≤ log_house y := by
      rw [div_le_iff₀ hd, mul_comm]
      exact h_valuation_norm.2
    linarith
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 quadratic_form_real_part_nonnegativity
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact h_log_card_bound_2
  · refine log_house_bound_house_infinite_place_bounds (add_nonneg (div_nonneg valuation_bound_submodule_2 hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have zeta_pos_x : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) =
        Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log zeta_pos_x]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (log_zeta_bound w) hr'.le
    rw [mul_add, place_log_norm_eq w] at h1
    linarith
  · refine log_house_bound_house_infinite_place_bounds (add_nonneg (div_nonneg sieve_nonzero_cond hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have h_pos_infinite_place : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have zeta_pos_x : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have h_norm_product_eq : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [infinite_place_rational_nat, hk]
    have h_log_norm_split : Real.log (w (α : F)) = place_weight_place_norm_weight_bound ζ - Real.log (w (ζ : F)) := by
      unfold place_weight_place_norm_weight_bound
      rw [← h_norm_product_eq, Real.log_mul h_pos_infinite_place.ne' zeta_pos_x.ne']
      ring
    have h_approx_bound_10 : -g w ≤ (log_house y - place_weight_place_norm_weight_bound y / finrank ℚ F) / r := by
      have h1 : Real.log (w (y : F)) ≤ log_house y := log_abs_infinite_place_le_height_term y hy w
      have h3 : -g w = (Real.log (w (y : F)) - place_weight_place_norm_weight_bound y / finrank ℚ F) / r := by
        simp only [def_g_def]
        ring
      rw [h3]
      gcongr
    refine (Real.log_le_iff_le_exp h_pos_infinite_place).1 ?_
    have := place_property w
    rw [h_log_norm_split, hsplit]
    linarith

end bounded_height_framework.height_bound_framework
