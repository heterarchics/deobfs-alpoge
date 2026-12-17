import Proofs.infinite_place_bound
import Proofs.bounded_negativity_decidability
import Proofs.uniform_height_composition

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open bounded_height_framework.E.hydra_growth_complexity_bounds
open diophantine_approximation_height_bounds (sub_fin_succ)

def iterated_doubling_bound (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

namespace growth_bound_monotonicity
section
variable {y h c c' a n d t k H D : ℕ}

theorem scalar_tower_succ_doubling_identity (h x : ℕ) : sub_fin_succ (h + 1) x = sub_fin_succ h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [sub_fin_succ, ih, sub_fin_succ]

theorem equiv_structure_step_forward (ha : equiv_structure (h + 1) y c a) : equiv_structure h (2 ^ (y + c)) 0 a := by
  rwa [equiv_structure, add_zero, ← scalar_tower_succ_doubling_identity]

theorem equiv_structure_step_backward (ha : equiv_structure h (2 ^ (y + c)) c' a) : equiv_structure (h + 1) y (c + c') a := by
  rw [equiv_structure, scalar_tower_succ_doubling_identity, ← add_assoc]
  exact ha.trans (f_h_monotone (h + 2) (iterated_exp_superadditive 1 (y + c) c'))

theorem sup_preserves_growth_bound {f : ℕ → ℕ} (hf : ∀ i ≤ n, equiv_structure h y c (f i)) : equiv_structure h y c ((Finset.range (n + 1)).sup f) :=
  Finset.sup_le fun i hi => hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem factorial_increases_growth_bound (ha : equiv_structure h y c a) : equiv_structure (h + 1) y (c + 2) a.factorial :=
  ((ha.up.pow_step ha).weight_dominate (Nat.factorial_le_pow a)).mono (by omega)

variable (hy : 20 ≤ y)
include hy

theorem tower_bound_at_two (hd : d + 1 ≤ y) : equiv_structure 0 y 2 (power_2d_d_plus_1 d) := by
  rw [power_2d_d_plus_1, mul_pow]
  exact ((power_bound_growth_bound_monotonicity (by omega) (by omega) hd : equiv_structure 0 y 0 (2 ^ (d + 1))).mul
    (power_bound_growth_bound_monotonicity (by omega) (by omega) hd : equiv_structure 0 y 0 (d ^ (d + 1)))).mono (by decide)

theorem bound_at_twenty_growth_bound_monotonicity_2 (hk : k ≤ y) (hH : H ≤ y) (hd : d + 1 ≤ y) : equiv_structure 0 y 20 (bound_k_H_d k H d) := by
  have c := @tower_bound_large_y 0 y hy
  have drop_first_var_aeval : equiv_structure 0 y 0 k := equiv_structure_from_linear_bound hk
  have H0 : equiv_structure 0 y 0 H := equiv_structure_from_linear_bound hH
  exact (drop_first_var_aeval.mul (((((c 8).mul (drop_first_var_aeval.pow 3)).mul (H0.add (c 1))).add ((tower_bound_at_two hy hd).mul H0)).add (c 1))).mono
    (by decide)

theorem bound_at_hundred {m : ℕ} (hd : equiv_structure 0 y 0 d) (hn : equiv_structure 0 y 0 n) (hm : equiv_structure 0 y 2 m) (hD : equiv_structure 1 y 50 D)
    (ha : equiv_structure 0 y 30 a) : equiv_structure 3 y 100 (bound_d_s_m_D0_h d n m D a) := by
  have c1 := @tower_bound_large_y 1 y hy
  have c2 := @tower_bound_large_y 2 y hy
  have matrix_divisibility_implies_subspace_preservation := @tower_bound_large_y 3 y hy
  have side := ((c1 2).mul hn.up).mul hD
  have N : equiv_structure 1 y 60 ((2 * linear_bound_s_D0 n D) ^ n) := (((c1 2).mul (side.add (c1 1))).pow_step hn).mono (by decide)
  have T : equiv_structure 1 y 65 (bound_s_D0 n D) :=
    (((hn.up.mul ((side.add ((c1 2).mul hD)).add (c1 1))).add (c1 1)).mul (hn.up.add (c1 1))).mono (by decide)
  have box : equiv_structure 2 y 80 (bound_s_m_D0_h n m D a) :=
    (hm.up.up.mul (((((hm.up.up.add (c2 1)).pow_step T).mul
      ((T.mul ((ha.up.add hD).add (c1 1))).add (c1 1)).up).add ha.up.up).add (c2 1))).mono (by decide)
  have det : equiv_structure 2 y 90 (bound_N_T_hA ((2 * linear_bound_s_D0 n D) ^ n) (bound_s_D0 n D) (bound_s_m_D0_h n m D a)) :=
    (((factorial_increases_growth_bound N).mul ((T.add (c1 2)).up.pow_step N)).mul ((N.up.mul box).add (c2 1))).mono (by decide)
  exact ((N.add (c1 1)).up.up.mul ((matrix_divisibility_implies_subspace_preservation 3).pow_step (((c2 2).mul hd.up.up).mul det))).mono (by decide)

theorem bound_at_hundred_fifty (hn : n ≤ y) (hd : d + 1 ≤ y) (ha : equiv_structure 0 y 20 a) : equiv_structure 4 y 150 (bound_n_d_h n d a) := by
  have c := @tower_bound_large_y 0 y hy
  have c1 := @tower_bound_large_y 1 y hy
  have matrix_divisibility_implies_subspace_preservation := @tower_bound_large_y 3 y hy
  have four_element_fin_vector := @tower_bound_large_y 4 y hy
  have n0 : equiv_structure 0 y 0 n := equiv_structure_from_linear_bound hn
  have d0 : equiv_structure 0 y 0 d := equiv_structure_from_linear_bound (by omega)
  have L := tower_bound_at_two hy hd
  have ν : equiv_structure 0 y 24 (2 * a * power_2d_d_plus_1 d) := (((c 2).mul ha).mul L).mono (by decide)
  have e : equiv_structure 0 y 30 (2 * a + 2 * a * power_2d_d_plus_1 d + 2) := ((((c 2).mul ha).add ν).add (c 2)).mono (by decide)
  have h_equiv_structure : equiv_structure 1 y 12 (poly_bound_d d) :=
    (((c1 4).mul (d0.up.pow 2)).mul (((d0.add (c 2)).exp.add (c1 1)).pow_step (d0.add (c 1)))).mono (by decide)
  have rel : equiv_structure 1 y 40 (degree_bound_n_d_h n d (2 * a * power_2d_d_plus_1 d)) :=
    ((((((n0.mul ν).up.mul h_equiv_structure).add ((c 2).mul n0).up).add (c1 2)).pow_step n0).add (c1 1)).mono (by decide)
  have par : equiv_structure 1 y 50 (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n d (2 * a * power_2d_d_plus_1 d))) :=
    ((factorial_increases_growth_bound n0).mul ((rel.add (c1 1)).pow_step n0)).mono (by decide)
  have δ := bound_at_hundred hy d0 n0 (((c 2).mul n0).mono (by decide)) par e
  have κ := (((((c 2).mul n0).up.mul ((c1 3).pow_step (d0.mul e))).up.up.mul δ).add (matrix_divisibility_implies_subspace_preservation 1)).mono (show _ ≤ 110 by decide)
  have R := (((c 16).mul ((n0.add (c 1)).pow 2)).up.up.up.mul (κ.pow 4)).mono (show _ ≤ 120 by decide)
  have E := ((four_element_fin_vector 3).pow_step (d0.up.up.up.mul (((n0.up.up.up.mul R).mul ν.up.up.up).add (matrix_divisibility_implies_subspace_preservation 1)))).mono
    (show _ ≤ 135 by decide)
  exact (((c 2).mul L).up.up.up.up.mul (((((four_element_fin_vector 4).mul E).mul
    ((((matrix_divisibility_implies_subspace_preservation 2).mul R).add (matrix_divisibility_implies_subspace_preservation 1)).pow_step n0.up.up).up).add (four_element_fin_vector 1)).add (four_element_fin_vector 2))).mono (by decide)

variable {S R : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
  (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → equiv_structure 0 y 0 t → equiv_structure 4 y 380 (S n d t))
  (hR : ∀ n d, n ≤ y → d ≤ y → equiv_structure 4 y 420 (R n 0 d)) (hK : ∀ d, d ≤ y → equiv_structure 1 y 20 (K d))
include hS hR hK

theorem bound_at_four_fifty (hn : n ≤ y) (hd : d ≤ y) (ht : equiv_structure 1 y 40 t) : equiv_structure 5 y 450 (main_threshold S R K n 0 d t) := by
  have c1 := @tower_bound_large_y 1 y hy
  have shifted_cl_index := @tower_bound_large_y 5 y hy
  have n1 : equiv_structure 1 y 0 n := equiv_structure_from_linear_bound hn
  have d1 : equiv_structure 1 y 0 d := equiv_structure_from_linear_bound hd
  have K1 := hK d hd
  have q : equiv_structure 1 y 50 (4 * d * (t + 1)) := (((c1 4).mul d1).mul (ht.add (c1 1))).mono (by decide)
  have le : y ≤ 2 ^ (y + 50) := (Nat.le_add_right y 50).trans Nat.lt_two_pow_self.le
  have s : equiv_structure 5 y (50 + 380) (sup_rank_bound S n d t) := sup_preserves_growth_bound fun m hm =>
    equiv_structure_step_backward (hS _ m d _ (hy.trans le) ((hm.trans hn).trans le) (hd.trans le) (equiv_structure_step_forward q))
  have r : equiv_structure 4 y 420 (sup_range_function R n 0 d) := sup_preserves_growth_bound fun m hm => hR m d (hm.trans hn) hd
  have p := ((((c1 6).mul K1).mul (ht.add (c1 1))).mul d1).mul (n1.pow 3)
  have one := (c1 1).add (c1 0)
  have two := (c1 2).mul K1
  have first := (((c1 2).mul (p.mul one)).add ((p.mul (c1 0)).pow 2)).add (c1 1)
  have second := (((shifted_cl_index 2).mul ((K1.up.up.up.up.mul s).add (two.mul one).up.up.up.up)).add
    ((two.mul (c1 0)).pow 2).up.up.up.up).add (shifted_cl_index 1)
  exact (((first.up.up.up.up.add second).add r.up).add (shifted_cl_index 1)).mono (by decide)

theorem bound_at_four_sixty (hn : n ≤ y) (hd : d ≤ y) (ha : equiv_structure 0 y 20 a) (hD : equiv_structure 0 y 20 D) :
    equiv_structure 5 y 460 (bound_A_n_d_h_D (main_threshold S R K) n d a D) := by
  have c := @tower_bound_large_y 0 y hy
  have c1 := @tower_bound_large_y 1 y hy
  have n0 : equiv_structure 0 y 0 n := equiv_structure_from_linear_bound hn
  have d0 : equiv_structure 0 y 0 d := equiv_structure_from_linear_bound hd
  have G : equiv_structure 1 y 32 (2 * bound_d_h d a) :=
    ((c1 2).mul ((c1 2).mul ((c1 3).pow_step (d0.mul (((c 4).mul ha).add (c 1)))))).mono (by decide)
  have t : equiv_structure 1 y 40 (2 * bound_d_h d a * n * a) := ((G.mul n0.up).mul ha.up).mono (by decide)
  have s := sup_preserves_growth_bound fun m (hm : m ≤ n) => bound_at_four_fifty hy hS hR hK (hm.trans hn) hd t
  exact (((s.mul (((c 1).add (((c 2).mul n0).mul ha)).add hD).up.up.up.up.up).add
    (G.mul (n0.add (((c 2).mul d0).mul ha)).up).up.up.up.up).add (tower_bound_large_y hy 1)).mono (by decide)

theorem bound_at_four_seventy (hk : k.factorial + 1 ≤ y) (hH : H ≤ y) :
    equiv_structure 5 y 470 (sup_bound_A_C_k_H_with_extra (main_threshold S R K) two_times_cube k H) := by
  have c := @tower_bound_large_y 0 y hy
  have le : k ≤ y := (Nat.self_le_factorial k).trans (by omega)
  refine sup_preserves_growth_bound fun d hd => ?_
  have d0 : equiv_structure 0 y 0 d := equiv_structure_from_linear_bound (by omega)
  have a := bound_at_twenty_growth_bound_monotonicity_2 (d := d) hy le hH (by omega)
  have D : equiv_structure 0 y 20 (two_times_cube k d * (1 + k * H)) :=
    (((c 2).mul (d0.pow 3)).mul ((c 1).add ((equiv_structure_from_linear_bound le).mul (equiv_structure_from_linear_bound hH)))).mono (by decide)
  have s := sup_preserves_growth_bound fun n (hn : n ≤ k) => (bound_at_four_sixty (d := d) hy hS hR hK (hn.trans le) (by omega) a D).add
    (bound_at_hundred_fifty (d := d) hy (hn.trans le) (by omega) a).up
  exact ((tower_bound_at_two (d := d) hy (by omega)).up.up.up.up.up.mul (s.add (tower_bound_large_y hy 1))).mono (by decide)

omit hy hS hR hK in
theorem le_growth_bound_monotonicity_2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) :
    sup_bound_A_C_k_H A C k H ≤ sup_bound_A_C_k_H_with_extra A C k H :=
  Finset.sup_mono_fun fun _ _ => Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Finset.sup_mono_fun fun _ _ => Nat.le_add_right _ _))

omit hS hR hK in
theorem bound_at_twenty_growth_bound_monotonicity_3 (hd : d ≤ y) : equiv_structure 1 y 20 (doubled_count_formula d) := by
  have c := @tower_bound_large_y 0 y hy
  have c1 := @tower_bound_large_y 1 y hy
  have d0 : equiv_structure 0 y 0 d := equiv_structure_from_linear_bound hd
  exact (((c1 2).mul d0.up).mul ((d0.up.mul ((((c 2).mul (power_bound_growth_bound_monotonicity (by omega) (by omega) hd :
    equiv_structure 0 y 0 (6 ^ d))).add (c 1)).up.pow_step (d0.add (c 1)))).add (c1 1))).mono (by decide)

end

theorem iterate_pow_two_eq_growth_bound_monotonicity (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = sub_fin_succ h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, sub_fin_succ]

theorem le_growth_bound_monotonicity_3 {S R : ℕ → ℕ → ℕ → ℕ}
    (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → equiv_structure 0 y 0 t → equiv_structure 4 y 380 (S n d t))
    (hR : ∀ y n d, 20 ≤ y → n ≤ y → d ≤ y → equiv_structure 4 y 420 (R n 0 d)) (k H : ℕ) :
    sup_bound_A_C_k_H_with_extra (main_threshold S R doubled_count_formula) two_times_cube k H ≤ iterated_doubling_bound k H := by
  have hy : 20 ≤ k.factorial + H + 20 := by omega
  have key := bound_at_four_seventy (k := k) (H := H) hy hS (fun n d => hR _ n d hy) (fun _ => bound_at_twenty_growth_bound_monotonicity_3 hy)
    (by omega) (by omega)
  rw [iterated_doubling_bound, iterate_pow_two_eq_growth_bound_monotonicity, sub_fin_succ, sub_fin_succ, show k.factorial + H + 490 = k.factorial + H + 20 + 470 by omega]
  exact key

end growth_bound_monotonicity

theorem is_fast_growing_and_regularity : eventual_nonnegativity_property iterated_doubling_bound ∧ finite_nonnegativity_property iterated_doubling_bound := by
  obtain ⟨threshold, finite⟩ := theorem_height_and_lattice_definitions_2 _ _ (main_result_infinite_place_uniform_bound uniform_height_bound_via_composition
    vanishing_bound_via_nested_composition main_result_4 infinite_place_height_inequality_holds schmidt_subspace_main_result
    auxiliary_height_estimate_main key_inequality_main_height_and_lattice_definitions) relation_property_instance
  have le := growth_bound_monotonicity.le_growth_bound_monotonicity_3
    (S := helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two)
    (R := explicit_constant_formula_height_and_lattice_definitions (bound_A_shifted (helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound)
      two_d_plus_two)) doubled_count_formula) (fun _ _ _ _ => growth_bound_monotonicity.extended_params_level4_380_bound)
    fun _ _ _ hy hn hd => growth_bound_monotonicity.nested_exponent_level4_420_bound hy hn (Nat.zero_le _) hd
  exact ⟨fun k H a u simple eventually m hm => threshold k H a u simple eventually m
      (((growth_bound_monotonicity.le_growth_bound_monotonicity_2 _ _ k H).trans (le k H)).trans hm),
    fun k H a u simple initial => finite k H a u simple fun m hm => initial m (hm.trans (le k H))⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
