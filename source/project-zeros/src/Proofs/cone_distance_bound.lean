module

public import Proofs.foldl_distance_bound
public import Proofs.cone_distance_bound_4
public import Proofs.approximation_error_bound_6
public import Proofs.cone_approximation_element
public import Proofs.reindex_ring_equivariance
public import Proofs.outer_measure_properties
public import Proofs.equidistribution_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Dg : dense_data_structure W}

theorem cone_distance_bound_sieve_cone_convolution_main_constructions_2 (good_points_density : zeta_measure_structure Dg) {n r : ℕ} [NeZero (p ^ n)] {ν Θ Λ D : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D] {S : ℝ}
    (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁] (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × Λ) : ℝ) ≤ S) (X : Fin (r + 1) × ν → product_finite_type → D → ZMod q₁)
    {T : product_finite_type → Θ} (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T)) (hH : H (shifted_pair (fun o x => X x o) T) ≤ S ^ 2)
    (B : Fin (r + 1) → partition_block)
    (hB : ∀ l, (B l).Is (shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).is_compatible_with fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
    (F₀ : Fin (r + 1) × ν → product_finite_type → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → product_finite_type → D → Fin (q₁ / p ^ n))
    (affine_theta_formula : uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) T))
    (hX : ∀ x j, probability_x (fun o => (((X x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ ((p ^ n : ℕ) : ℝ) / q₁)
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (A : (Fin (r + 1) × ν) × Λ → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A i)) (ϱ : ℝ≥0) (h_coe_to_nnreal_le : (ϱ : ℝ) ≤ S) (h_kernel_cond : ∀ i, ∀ μ ∈ open_interval_one_to_p p, A i 0 μ ≤ ϱ)
    (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (dependent_on_subset_2 dependent_on_subset : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → dependent_on_subset_2 x = dependent_on_subset x) → φ i t Y dependent_on_subset_2 = φ i t Y' dependent_on_subset) :
    dist (foldl_step_construction W B ϱ (additive_combinatorics_sieve.Cone.cone_module_from_family good_points_density n A fun o i =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1 o) i.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o))
      (additive_combinatorics_sieve.Cone.cone_module_from_family good_points_density n A fun o i => R (F₀ i.1 o) i.2) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have nonvanishing_log_representation := log_card_fiber_bound X hU hH
  have pow_n_le_q1 : ((p ^ n : ℕ) : ℝ) ≤ q₁ := by
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    push_cast
    nlinarith
  have hpq : p ^ n ≤ q₁ := by exact_mod_cast pow_n_le_q1
  have hpos : 0 < q₁ / p ^ n := Nat.div_pos hpq (Nat.pos_of_ne_zero (NeZero.ne _))
  have hpr := approximation_disagreement_bound_cone_approximation_reindexing hS hq₁ X hU hH F₀ Q affine_theta_formula hX
  have log_bound_30 := log_card_bound_via_isomorphism hpq X hU hH R
  have h_rpow_mono : S ^ (-78 : ℝ) ≤ S ^ (-77 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  set is_fourier_type : Fin (r + 1) × ν → product_finite_type → D → ZMod (p ^ n) := fun x o j => (((X x o j).val : ℕ) : ZMod (p ^ n))
    with h_nonzero_3
  set restricted_subring_mem : Fin (r + 1) × ν → product_finite_type → D → Fin (q₁ / p ^ n) :=
    fun x o j => ⟨(X x o j).val / p ^ n % (q₁ / p ^ n), Nat.mod_lt _ hpos⟩ with hQx
  have chi_exists : ∀ o, (∀ x j, X x o j = lift_zmod_pair (p ^ n) q₁ (F₀ x o j) (Q x o j)) → ∀ x, is_fourier_type x o = F₀ x o ∧ restricted_subring_mem x o = Q x o := by
    intro o h x
    have hlt : ∀ j, (F₀ x o j).val + p ^ n * (Q x o j : ℕ) < q₁ := by
      intro j
      have h1 : (F₀ x o j).val < p ^ n := ZMod.val_lt _
      have h2 : (Q x o j : ℕ) + 1 ≤ q₁ / p ^ n := (Q x o j).isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have complex_sign_to_zmod2 : ∀ j, (X x o j).val = (F₀ x o j).val + p ^ n * (Q x o j : ℕ) := by
      intro j
      rw [h x j, lift_zmod_pair, ZMod.val_natCast_of_lt (hlt j)]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · show (((X x o j).val : ℕ) : ZMod (p ^ n)) = F₀ x o j
      rw [complex_sign_to_zmod2 j, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · apply Fin.ext
      simp only [hQx, complex_sign_to_zmod2 j]
      have hp : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
        Nat.mod_eq_of_lt (Q x o j).isLt]
  have key := cone_approximation_reindexing.cone_distance_bound_cone_approximation_reindexing (W := W) good_points_density (rk := fun i : (Fin (r + 1) × ν) × Λ => i.1.1)
    hA h_kernel_cond B (fun l => shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) hB
    (fun l => shifted_pair T (shifted_pair (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))
    (fun _ => S ^ (-14 : ℝ)) (fun _ => S ^ (-13 : ℝ))
    (fun l => approximation_error_bound_cone_approximation_reindexing hS hq₁ X hU nonvanishing_log_representation F₀ Q affine_theta_formula hpr l)
    (V := fun o => (T o, fun x j => Q x o j)) (E := fun o i => R (F₀ i.1 o) i.2)
    (reindex_via_ring_equiv F₀ Q affine_theta_formula R)
    (fun l o o' h => by
      funext x
      have h2 := congrFun (congrArg (fun z => z.2.1) h) ⟨x.1.1, x.2⟩
      simp only at h2
      simp only [h2])
    (fun l => reindex_truncated_via_ring_equiv F₀ Q affine_theta_formula R l) u (fun i diagonal_torus_element_root_group_frobenius Y => φ i diagonal_torus_element_root_group_frobenius.1 Y diagonal_torus_element_root_group_frobenius.2)
    (fun x t Y Y' h => hφ x t.1 Y Y' t.2 t.2 h fun _ _ => rfl)
    (fun l x hx o o' h => by
      have hT : T o = T o' := congrArg Prod.fst h
      have hF : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, F₀ y o = F₀ y o' := fun y =>
        congrFun (congrArg (fun z => z.2.1) h) y
      have hQ : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, Q y o = Q y o' := fun y =>
        congrFun (congrArg (fun z => z.2.2) h) y
      simp only
      rw [hT]
      apply hφ
      · intro j hj
        simp only [hF ⟨j.1, lt_of_lt_of_le hj hx⟩]
      · intro y hy
        exact hQ ⟨y, lt_of_lt_of_le hy hx⟩)
    (fun l => by
      obtain ⟨y₀, hfix, hd⟩ := orbit_point_near_fixed_point (W := W) good_points_density (σ := {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l})
        (fun α => hA α) (fun α => h_kernel_cond α) hS h_coe_to_nnreal_le (reindex_with_unit_scaling_and_phi F₀ Q affine_theta_formula R u φ hφ l)
        (V := shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
          (u i : ZMod (p ^ n)) * R (is_fourier_type i.1.1 o) i.1.2 +
            φ i (T o) (fun j => if j.1.1 < l then R (is_fourier_type j.1 o) j.2 else 0)
              fun x => if x.1 < l then restricted_subring_mem x o else fun _ => ⟨0, hpos⟩)
        (hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
        (by
          intro o o' h
          have hT : T o = T o' := congrArg Prod.fst h
          have hX' : ∀ y : Fin (r + 1) × ν, y.1 < l → X y o = X y o' := fun y hy =>
            congrFun (congrArg Prod.snd h) ⟨y, hy⟩
          have e1 : ∀ y : Fin (r + 1) × ν, y.1 < l → is_fourier_type y o = is_fourier_type y o' := fun y hy => by
            simp only [h_nonzero_3, hX' y hy]
          have e2 : ∀ y : Fin (r + 1) × ν, y.1 < l → restricted_subring_mem y o = restricted_subring_mem y o' := fun y hy => by
            simp only [hQx, hX' y hy]
          have hY : (fun j : (Fin (r + 1) × ν) × Λ => if j.1.1 < l then R (is_fourier_type j.1 o) j.2 else 0) =
              fun j => if j.1.1 < l then R (is_fourier_type j.1 o') j.2 else 0 := by
            funext j
            split_ifs with hj
            · rw [e1 j.1 hj]
            · rfl
          have hQ' : (fun x : Fin (r + 1) × ν => if x.1 < l then restricted_subring_mem x o else fun _ => (⟨0, hpos⟩ : Fin (q₁ / p ^ n))) =
              fun x => if x.1 < l then restricted_subring_mem x o' else fun _ => ⟨0, hpos⟩ := by
            funext x
            split_ifs with hx
            · rw [e2 x hx]
            · rfl
          funext i
          simp only [hT, e1 i.1.1 i.2, hY, hQ'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans log_bound_30)
        (le_trans (sieve_projection_bounds.entropy_monotone_in_event fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          have hr := fun x => chi_exists o hc x
          simp only [(hr i.1.1).1]
          congr 1
          apply hφ
          · intro j hj
            simp only [if_pos (lt_trans hj i.2), (hr j.1).1]
          · intro x hx
            simp only [if_pos (lt_trans hx i.2), (hr x).2]) (hpr.trans h_rpow_mono))
      exact ⟨y₀, modular_pair_constructions.is_implies_measurable (hB l) hfix, hd⟩)
    (fun l => by
      obtain ⟨z₀, hfix, hd⟩ := orbit_point_near_fixed_point (W := W) good_points_density (σ := {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1})
        (fun α => hA α) (fun α => h_kernel_cond α) hS h_coe_to_nnreal_le (uniform_random_variable.fst_2 (reindex_truncated_via_ring_equiv F₀ Q affine_theta_formula R l))
        (V := fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (is_fourier_type i.1.1 o) i.1.2)
        (hU.1.comp fun z (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => z.1 x.1)
        (by
          intro o o' h
          funext i
          have hX' := congrFun h ⟨i.1.1, i.2⟩
          simp only at hX'
          simp only [h_nonzero_3, hX'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans log_bound_30)
        (le_trans (sieve_projection_bounds.entropy_monotone_in_event fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          simp only [(chi_exists o hc i.1.1).1]) (hpr.trans h_rpow_mono))
      exact ⟨z₀, stabilizer_of_coloring.sqrt_2 hfix (hoff l), hd⟩)
  refine key.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have one_minus_s_sq : (ϱ : ℝ) * S ^ (-14 : ℝ) ≤ S ^ (-13 : ℝ) := by
    have : S ^ (-13 : ℝ) = S * S ^ (-14 : ℝ) := by
      rw [show (-13 : ℝ) = 1 + (-14) by norm_num, Real.rpow_add hS0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right h_coe_to_nnreal_le (by positivity)
  push_cast
  nlinarith [Real.rpow_nonneg hS0.le (-13 : ℝ)]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
