module

public import Proofs.density_bound_content_one
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

public section

namespace valuation_height_bounds_4

open Finset MvPolynomial

private lemma zmod_fiber_card_integer_interval_upper (p : ℕ) (hp : 0 < p) (a b : ℤ) (hab : a ≤ b)
    (r : ZMod p) :
    (#{t ∈ Icc a b | ((t : ℤ) : ZMod p) = r} : ℝ) ≤ ((b - a : ℤ) : ℝ) / p + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hinj : Set.InjOn (fun t : ℤ => (t - a) / (p : ℤ))
      ({t ∈ Icc a b | ((t : ℤ) : ZMod p) = r} : Finset ℤ) := by
    intro t ht t' ht' h
    simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
    have infimum_related_value : (t - a) % (p : ℤ) = (t' - a) % (p : ℤ) := by
      have := (ZMod.intCast_eq_intCast_iff' t t' p).1 (ht.2.trans ht'.2.symm)
      rw [Int.sub_emod, this, ← Int.sub_emod]
    have e1 := Int.mul_ediv_add_emod (t - a) (p : ℤ)
    have e2 := Int.mul_ediv_add_emod (t' - a) (p : ℤ)
    simp only at h
    rw [h, infimum_related_value] at e1
    linarith
  have hmaps : ∀ t ∈ ({t ∈ Icc a b | ((t : ℤ) : ZMod p) = r} : Finset ℤ),
      (fun t : ℤ => (t - a) / (p : ℤ)) t ∈ Icc (0 : ℤ) ((b - a) / p) := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    exact mem_Icc.2 ⟨Int.ediv_nonneg (by omega) hp'.le, Int.ediv_le_ediv hp' (by omega)⟩
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hcard
  have hq : 0 ≤ (b - a) / (p : ℤ) := Int.ediv_nonneg (by omega) hp'.le
  have h_antidiag_card_bound : ((#{t ∈ Icc a b | ((t : ℤ) : ZMod p) = r} : ℕ) : ℤ) ≤ (b - a) / (p : ℤ) + 1 := by
    omega
  have hmul : (b - a) / (p : ℤ) * p ≤ b - a := Int.ediv_mul_le _ hp'.ne'
  have hle : (((b - a) / (p : ℤ) : ℤ) : ℝ) ≤ ((b - a : ℤ) : ℝ) / p := by
    rw [le_div_iff₀ (by exact_mod_cast hp)]
    exact_mod_cast hmul
  have h_card_bound_26 : (#{t ∈ Icc a b | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      (((b - a) / (p : ℤ) : ℤ) : ℝ) + 1 := by
    exact_mod_cast h_antidiag_card_bound
  linarith

private lemma eval_map_commutes_with_reduction (p : ℕ) {n : ℕ} (R : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) :
    eval (fun i => (y i : ZMod p)) (R.map (Int.castRingHom (ZMod p))) = (eval y R : ZMod p) := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private lemma box_mod_p_cardinality_bound (p : ℕ) (hp : 0 < p) {n : ℕ} (a b : Fin n → ℤ)
    (depth_bound_hypothesis : ∀ i, (p : ℝ) ≤ ((b i - a i : ℤ) : ℝ)) (r : Fin n → ZMod p) :
    (#{y ∈ Icc a b | (fun i => ((y i : ℤ) : ZMod p)) = r} : ℝ) ≤ (2 / p) ^ n * #(Icc a b) := by
  have last_component_2 : ({y ∈ Icc a b | (fun i => ((y i : ℤ) : ZMod p)) = r} : Finset (Fin n → ℤ)) =
      Fintype.piFinset fun i => {t ∈ Icc (a i) (b i) | ((t : ℤ) : ZMod p) = r i} := by
    ext y
    simp only [mem_filter, Pi.Icc_eq, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have h_has_fderiv_2 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [last_component_2, Fintype.card_piFinset, Pi.card_Icc, Nat.cast_prod, Nat.cast_prod]
  calc (∏ i, (#{t ∈ Icc (a i) (b i) | ((t : ℤ) : ZMod p) = r i} : ℝ))
      ≤ ∏ i, ((2 / p) * (#(Icc (a i) (b i)) : ℝ)) := by
        gcongr with i
        have h0 : (0 : ℝ) ≤ ((b i - a i : ℤ) : ℝ) := h_has_fderiv_2.le.trans (depth_bound_hypothesis i)
        have k_nonneg : (0 : ℤ) ≤ b i - a i := by exact_mod_cast h0
        have hc : (#(Icc (a i) (b i)) : ℝ) = ((b i - a i : ℤ) : ℝ) + 1 := by
          rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
          push_cast
          ring
        refine (zmod_fiber_card_integer_interval_upper p hp (a i) (b i) (by omega) (r i)).trans ?_
        rw [hc, div_add_one h_has_fderiv_2.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right h_has_fderiv_2]
        linarith [depth_bound_hypothesis i]
    _ = (2 / p) ^ n * ∏ i, (#(Icc (a i) (b i)) : ℝ) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

private lemma schwartz_zippel_bound_local_density_root_counting_2 (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : MvPolynomial (Fin n) (ZMod p)) (hQ : Q ≠ 0) :
    (#{r : Fin n → ZMod p | eval r Q = 0} : ℝ) ≤ Q.totalDegree * (p : ℝ) ^ n / p := by
  have h := schwartz_zippel_totalDegree hQ (univ : Finset (ZMod p))
  rw [Fintype.piFinset_univ, card_univ, ZMod.card] at h
  have h' := (NNRat.cast_le (K := ℝ)).2 h
  push_cast at h'
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h'' := (div_le_iff₀ (by positivity)).1 h'
  calc _ ≤ (Q.totalDegree : ℝ) / p * p ^ n := h''
    _ = _ := by ring

theorem schmidt_subspace_bound_valuation_height_bounds_5_2 : schmidt_subspace_bound_valuation_height_bounds_5_3 := by
  intro n R hR
  set D : ℝ := (R.totalDegree : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  refine ⟨2 ^ n * D + n * D, ?_, ?_⟩
  · intro p a b hp h_weights_transform depth_bound_hypothesis
    have : Fact p.Prime := ⟨hp⟩
    classical
    set Q := R.map (Int.castRingHom (ZMod p)) with hQ
    set Z : Finset (Fin n → ZMod p) := {r | eval r Q = 0} with z_def_3
    have h_has_fderiv_2 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hsub : {y ∈ Icc a b | (p : ℤ) ∣ eval y R} ⊆
        Z.biUnion fun r => {y ∈ Icc a b | (fun i => ((y i : ℤ) : ZMod p)) = r} := by
      intro y hy
      simp only [mem_filter] at hy
      simp only [mem_biUnion, mem_filter, Z, mem_univ, true_and]
      refine ⟨_, ?_, hy.1, rfl⟩
      rw [hQ, eval_map_commutes_with_reduction, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hy.2
    have hcard := (card_le_card hsub).trans card_biUnion_le
    have morphism_evaluation_at_points := schwartz_zippel_bound_local_density_root_counting_2 p Q h_weights_transform
    have total_coeff_degree : (Q.totalDegree : ℝ) ≤ D := by
      rw [hD, hQ, Nat.cast_le]
      simp only [totalDegree]
      exact Finset.sup_mono (support_map_subset _ _)
    have hB : (0 : ℝ) ≤ #(Icc a b) := by positivity
    calc (#{y ∈ Icc a b | (p : ℤ) ∣ eval y R} : ℝ)
        ≤ ∑ r ∈ Z, (#{y ∈ Icc a b | (fun i => ((y i : ℤ) : ZMod p)) = r} : ℝ) := by
          exact_mod_cast hcard
      _ ≤ ∑ r ∈ Z, (2 / p) ^ n * (#(Icc a b) : ℝ) :=
          sum_le_sum fun r _ => box_mod_p_cardinality_bound p hp.pos a b depth_bound_hypothesis r
      _ = #Z * ((2 / p) ^ n * #(Icc a b)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (D * p ^ n / p) * ((2 / p) ^ n * #(Icc a b)) := by
          gcongr
          exact morphism_evaluation_at_points.trans (by gcongr)
      _ = 2 ^ n * D * #(Icc a b) / p := by
          rw [div_pow]
          field_simp
      _ ≤ (2 ^ n * D + n * D) * #(Icc a b) / p := by
          apply div_le_div_of_nonneg_right _ h_has_fderiv_2.le
          have : 0 ≤ (n : ℝ) * D * #(Icc a b) := by positivity
          rw [add_mul]
          linarith
  · intro a b L hL depth_bound_hypothesis
    classical
    have hab : ∀ i, a i ≤ b i := fun i => by
      have h0 : (0 : ℝ) ≤ ((b i - a i : ℤ) : ℝ) := hL.le.trans (depth_bound_hypothesis i)
      have k_nonneg : (0 : ℤ) ≤ b i - a i := by exact_mod_cast h0
      omega
    have interval_lower_bound : ∀ i, L ≤ (#(Icc (a i) (b i)) : ℝ) := fun i => by
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by linarith [hab i])]
      have := depth_bound_hypothesis i
      push_cast at this ⊢
      linarith
    have h := schwartz_zippel_sum_degreeOf hR (fun i => Icc (a i) (b i))
    have h' := (NNRat.cast_le (K := ℝ)).2 h
    push_cast at h'
    have H_product_rule : (∏ i, (#(Icc (a i) (b i)) : ℝ)) = #(Icc a b) := by
      rw [Pi.card_Icc, Nat.cast_prod]
    have b_pos_x : (0 : ℝ) < #(Icc a b) := by
      exact_mod_cast (nonempty_Icc.2 (show a ≤ b from fun i => hab i)).card_pos
    rw [H_product_rule, div_le_iff₀ b_pos_x] at h'
    have hsum : ∑ i, (R.degreeOf i : ℝ) / #(Icc (a i) (b i)) ≤ n * D / L := by
      calc ∑ i, (R.degreeOf i : ℝ) / #(Icc (a i) (b i)) ≤ ∑ _i : Fin n, D / L := by
            refine sum_le_sum fun i _ => div_le_div₀ hD0 ?_ hL (interval_lower_bound i)
            rw [hD]
            exact_mod_cast degreeOf_le_totalDegree R i
        _ = n * D / L := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have morphism_evaluation_at_points : (#{y ∈ Icc a b | eval y R = 0} : ℝ) ≤ n * D / L * #(Icc a b) :=
      h'.trans (by gcongr)
    calc _ ≤ n * D / L * #(Icc a b) := morphism_evaluation_at_points
      _ = n * D * #(Icc a b) / L := by ring
      _ ≤ (2 ^ n * D + n * D) * #(Icc a b) / L := by
          apply div_le_div_of_nonneg_right _ hL.le
          have : 0 ≤ 2 ^ n * D * #(Icc a b) := by positivity
          rw [add_mul]
          linarith

end valuation_height_bounds_4
