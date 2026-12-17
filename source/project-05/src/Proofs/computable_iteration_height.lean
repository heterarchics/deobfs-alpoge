module

public import Proofs.squarefree_bezout_resultant

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

open Finset

variable {α : Type}

private def iterate_from_end (m : ℕ → α → α) (n : ℕ) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => m (n - 1 - k) (iterate_from_end m n x k)

private def iterate_with_step (g : α → ℕ) (m : ℕ → α → α) (step : ℕ → α → ℕ → ℕ) (n : ℕ) (x : α) :
    ℕ → ℕ
  | 0 => g (iterate_from_end m n x n)
  | j + 1 => step j (iterate_from_end m n x (n - 1 - j)) (iterate_with_step g m step n x j)

private theorem iterate_from_end_succ_index (m : ℕ → α → α) {n j : ℕ} (x : α) (hj : j + 1 ≤ n) :
    iterate_from_end m n x (n - j) = m j (iterate_from_end m n x (n - 1 - j)) := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - 1 - j, by omega⟩
  rw [hk, iterate_from_end, show n - 1 - k = j by omega, show n - 1 - j = k by omega]

private theorem iterate_with_step_matches_recursive_def {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) (n : ℕ) (x : α) :
    ∀ j, j ≤ n → iterate_with_step g m step n x j = f j (iterate_from_end m n x (n - j))
  | 0, _ => by rw [iterate_with_step, h0, Nat.sub_zero]
  | j + 1, hj => by
    rw [iterate_with_step, iterate_with_step_matches_recursive_def h0 hs n x j (by omega), iterate_from_end_succ_index m x hj, hs,
      show n - (j + 1) = n - 1 - j by omega]

variable [Primcodable α]

private theorem primrec2_pow_gaussian_theta_transformations : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pow_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec2_pow_gaussian_theta_transformations.to_comp.comp hf hg

private theorem computable_nat_sub_local_density_root_counting {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_nat_succ {f : α → ℕ} (hf : Computable f) : Computable fun a => f a + 1 :=
  computable_add_height_and_lattice_definitions hf (Computable.const 1)

private theorem finite_sum_computable {t : α → ℕ → ℕ} (ht : Computable fun p : α × ℕ => t p.1 p.2)
    {r : α → ℕ} (hr : Computable r) : Computable fun a => ∑ i ∈ range (r a), t a i := by
  refine (Computable.nat_rec (f := r) (g := fun _ => 0) (h := fun a q => q.2 + t a q.1) hr
    (Computable.const 0) (computable_add_height_and_lattice_definitions (Computable.snd.comp Computable.snd)
      (ht.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a
  dsimp only
  induction r a with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]

private theorem computable_iterate_from_end {m : ℕ → α → α}
    (hm : Computable fun p : ℕ × α => m p.1 p.2) :
    Computable fun q : (ℕ × α) × ℕ => iterate_from_end m q.1.1 q.1.2 q.2 := by
  have q_bracket_bound : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have pm_identity : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.2 := Computable.snd
  have hd := computable_nat_sub_local_density_root_counting (computable_nat_sub_local_density_root_counting (Computable.fst.comp (Computable.fst.comp r1))
    (Computable.const 1)) (Computable.fst.comp r2)
  have hnext := hm.comp (hd.pair (Computable.snd.comp r2))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2) (g := fun q => q.1.2)
    (h := fun q p => m (q.1.1 - 1 - p.1) p.2) pm_identity (Computable.snd.comp q_bracket_bound) hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (m (n - 1 - k)) ih

private theorem computable_iterate_with_step {g : α → ℕ} {m : ℕ → α → α} {step : ℕ → α → ℕ → ℕ}
    (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (reduce_polynomial_identity_to_S : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) :
    Computable fun q : (ℕ × α) × ℕ => iterate_with_step g m step q.1.1 q.1.2 q.2 := by
  have hA := computable_iterate_from_end hm
  have q_bracket_bound : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have pm_identity : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.2 := Computable.snd
  have h_divides_c_coeff := Computable.fst.comp r1
  have h_dvd_grade_diff := Computable.fst.comp r2
  have hbase := hg.comp (hA.comp (q_bracket_bound.pair (Computable.fst.comp q_bracket_bound)))
  have hd := computable_nat_sub_local_density_root_counting (computable_nat_sub_local_density_root_counting (Computable.fst.comp h_divides_c_coeff) (Computable.const 1)) h_dvd_grade_diff
  have hnext := reduce_polynomial_identity_to_S.comp (h_dvd_grade_diff.pair ((hA.comp (h_divides_c_coeff.pair hd)).pair (Computable.snd.comp r2)))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2)
    (g := fun q => g (iterate_from_end m q.1.1 q.1.2 q.1.1))
    (h := fun q p => step p.1 (iterate_from_end m q.1.1 q.1.2 (q.1.1 - 1 - p.1)) p.2) pm_identity
    hbase hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step k (iterate_from_end m n x (n - 1 - k))) ih

private theorem computable_recursive_function {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (reduce_polynomial_identity_to_S : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) :
    Computable fun p : ℕ × α => f p.1 p.2 := by
  have fiber_product_construction : Computable fun p : ℕ × α => p := Computable.id
  have hfst : Computable fun p : ℕ × α => p.1 := Computable.fst
  refine ((computable_iterate_with_step hg hm reduce_polynomial_identity_to_S).comp (fiber_product_construction.pair hfst)).of_eq fun p => ?_
  change iterate_with_step g m step p.1 p.2 p.1 = f p.1 p.2
  rw [iterate_with_step_matches_recursive_def h0 hs p.1 p.2 p.1 le_rfl, Nat.sub_self, iterate_from_end]

private theorem computable_euler_phi {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => tower_exponential_bound_local_density_root_counting (n x) (e x) (H x) :=
  computable_mul_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions (Computable.const 2) (computable_pow_height_and_lattice_definitions (computable_nat_succ he) hn))
    (computable_mul_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions (computable_nat_succ he) hn) hH)

private theorem computable_quadratic_degree_bound {e : α → ℕ} (he : Computable e) :
    Computable fun x => quadratic_degree_bound (e x) :=
  computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) he) he) he

private theorem computable_iterated_polynomial_bound {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => iterated_polynomial_bound (n x) (e x) (H x) :=
  computable_pow_height_and_lattice_definitions
    (computable_mul_height_and_lattice_definitions
     (computable_mul_height_and_lattice_definitions
      (computable_mul_height_and_lattice_definitions (computable_nat_succ (computable_mul_height_and_lattice_definitions (Computable.const 2) he))
       (computable_pow_height_and_lattice_definitions
        (computable_nat_succ (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) he) he)) hn))
      (computable_nat_succ he)) hH) (computable_nat_succ (computable_mul_height_and_lattice_definitions (Computable.const 2) he))

private theorem computable_augmented_degree_bound {e : α → ℕ} (he : Computable e) :
    Computable fun x => augmented_degree_bound (e x) :=
  computable_add_height_and_lattice_definitions (computable_quadratic_degree_bound he) he

private theorem computable_product_degree_iterated_bound {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => product_degree_iterated_bound (n x) (e x) (H x) :=
  computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions (computable_nat_succ he) hn) hH)
    (computable_iterated_polynomial_bound hn he hH)

private theorem computable_scaled_quadratic_bound {s e : α → ℕ} (hs : Computable s) (he : Computable e) :
    Computable fun x => scaled_quadratic_bound_local_density_root_counting (s x) (e x) :=
  computable_mul_height_and_lattice_definitions hs (computable_quadratic_degree_bound he)

private theorem computable_recursive_bound_base {s n e H : α → ℕ} (hs : Computable s) (hn : Computable n)
    (he : Computable e) (hH : Computable H) :
    Computable fun x => recursive_bound_base (s x) (n x) (e x) (H x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      recursive_bound_base p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have g_at_base : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g_at_base.comp mt
    have double_poly_map := g1.comp mt
    have implication_chain_3 := g2.comp mt
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have s1 := g_at_base.comp st
    have s2 := g1.comp st
    have main_theorem_chain_2_main_implication_chains := g2.comp st
    have main_theorem_chain_3_main_implication_chains : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    refine computable_recursive_function
      (f := fun s (x : ℕ × ℕ × ℕ) => recursive_bound_base s x.1 x.2.1 x.2.2)
      (g := fun x => x.2.2)
      (m := fun _ x => (x.1, x.2.1, tower_exponential_bound_local_density_root_counting (x.1 + 1) x.2.1 x.2.2))
      (step := fun _ x v => (quadratic_degree_bound x.2.1 + 1) ^ x.1 *
        iterated_polynomial_bound x.1 x.2.1 (tower_exponential_bound_local_density_root_counting (x.1 + 1) x.2.1 x.2.2) * v + x.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair m1
              (Computable.pair double_poly_map (computable_euler_phi (computable_nat_succ m1) double_poly_map implication_chain_3))
    · exact computable_add_height_and_lattice_definitions
              (computable_mul_height_and_lattice_definitions
               (computable_mul_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions (computable_nat_succ (computable_quadratic_degree_bound s2)) s1)
                (computable_iterated_polynomial_bound s1 s2
                 (computable_euler_phi (computable_nat_succ s1) s2 main_theorem_chain_2_main_implication_chains))) main_theorem_chain_3_main_implication_chains) main_theorem_chain_2_main_implication_chains
  exact base.comp (hs.pair (hn.pair (he.pair hH)))

private theorem computable_power_two_times_e_plus_one {n e : α → ℕ} (hn : Computable n) (he : Computable e) :
    Computable fun x => power_two_times_e_plus_one (n x) (e x) :=
  computable_mul_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions (Computable.const 2) hn) (computable_nat_succ he)

private theorem computable_linear_bound_in_e_a {n E group_local_satisfiability e a : α → ℕ} (hn : Computable n)
    (hE : Computable E) (h_sigma_12 : Computable group_local_satisfiability) (he : Computable e) (ha : Computable a) :
    Computable fun x => linear_bound_in_e_a (n x) (E x) (group_local_satisfiability x) (e x) (a x) :=
  computable_add_height_and_lattice_definitions
    (computable_add_height_and_lattice_definitions
     (computable_add_height_and_lattice_definitions h_sigma_12
      (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) he) (computable_power_two_times_e_plus_one hn hE)))
     (computable_power_two_times_e_plus_one hn hE))
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) he)
     (computable_nat_succ (computable_mul_height_and_lattice_definitions (computable_nat_succ ha) (computable_nat_succ hE))))

private theorem computable_exponential_bound_z_a {n E group_local_satisfiability a z : α → ℕ} (hn : Computable n)
    (hE : Computable E) (h_sigma_12 : Computable group_local_satisfiability) (ha : Computable a) (hz : Computable z) :
    Computable fun x => exponential_bound_z_a (n x) (E x) (group_local_satisfiability x) (a x) (z x) :=
  computable_nat_succ
    (computable_add_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions hz (computable_nat_succ ha))
     (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions (computable_nat_succ hE) hn) h_sigma_12)
      (computable_pow_height_and_lattice_definitions (Computable.const 2) hE)))

private theorem computable_recursive_sum_bound {n s e H a : α → ℕ} (hn : Computable n) (hs : Computable s)
    (he : Computable e) (hH : Computable H) (ha : Computable a) :
    Computable fun x => recursive_sum_bound (n x) (s x) (e x) (H x) (a x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      recursive_sum_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have g_at_base : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have eta2_over_eta3_cubed : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g_at_base.comp mt
    have double_poly_map := g1.comp mt
    have implication_chain_3 := g2.comp mt
    have galois_division_valuation := eta2_over_eta3_cubed.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := g_at_base.comp st
    have s2 := g1.comp st
    have main_theorem_chain_2_main_implication_chains := g2.comp st
    have main_theorem_chain_3_main_implication_chains := eta2_over_eta3_cubed.comp st
    have hypotheses_implication_chain : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_recursive_function
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => recursive_sum_bound n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.2.1)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2))
      (step := fun n x v => v +
        x.1 * linear_bound_in_e_a n (scaled_quadratic_bound_local_density_root_counting x.1 x.2.1) (recursive_bound_base x.1 n x.2.1 x.2.2.1) x.2.1
          x.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair (computable_mul_height_and_lattice_definitions m1 (computable_nat_succ double_poly_map))
              (Computable.pair double_poly_map (Computable.pair implication_chain_3 galois_division_valuation))
    · exact computable_add_height_and_lattice_definitions hypotheses_implication_chain
              (computable_mul_height_and_lattice_definitions s1
               (computable_linear_bound_in_e_a s0 (computable_scaled_quadratic_bound s1 s2)
                (computable_recursive_bound_base s1 s0 s2 main_theorem_chain_2_main_implication_chains) s2 main_theorem_chain_3_main_implication_chains))
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair ha))))

private theorem computable_recursive_sum_bound_z {n s e H a z : α → ℕ} (hn : Computable n)
    (hs : Computable s) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hz : Computable z) :
    Computable fun x => recursive_sum_bound_z (n x) (s x) (e x) (H x) (a x) (z x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      recursive_sum_bound_z p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    have g_at_base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have eta2_over_eta3_cubed : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have analytic_zeta_polynomial_dependence_result : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g_at_base.comp mt
    have double_poly_map := g1.comp mt
    have implication_chain_3 := g2.comp mt
    have galois_division_valuation := eta2_over_eta3_cubed.comp mt
    have transfer_integral_closure := analytic_zeta_polynomial_dependence_result.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := g_at_base.comp st
    have s2 := g1.comp st
    have main_theorem_chain_2_main_implication_chains := g2.comp st
    have main_theorem_chain_3_main_implication_chains := eta2_over_eta3_cubed.comp st
    have hypotheses_implication_chain := analytic_zeta_polynomial_dependence_result.comp st
    have e6_weight_finset : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_recursive_function
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        recursive_sum_bound_z n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (g := fun _ => 0)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      (step := fun n x v => v +
        exponential_bound_z_a n (scaled_quadratic_bound_local_density_root_counting x.1 x.2.1) (recursive_bound_base x.1 n x.2.1 x.2.2.1)
          x.2.2.2.1 x.2.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair (computable_mul_height_and_lattice_definitions m1 (computable_nat_succ double_poly_map))
              (Computable.pair double_poly_map (Computable.pair implication_chain_3 (Computable.pair galois_division_valuation transfer_integral_closure)))
    · exact computable_add_height_and_lattice_definitions e6_weight_finset
              (computable_exponential_bound_z_a s0 (computable_scaled_quadratic_bound s1 s2)
               (computable_recursive_bound_base s1 s0 s2 main_theorem_chain_2_main_implication_chains) main_theorem_chain_3_main_implication_chains hypotheses_implication_chain)
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair (ha.pair hz)))))

private theorem computable_cubic_r_A_a_bound {r A a : α → ℕ} (hr : Computable r) (hA : Computable A)
    (ha : Computable a) : Computable fun x => cubic_r_A_a_bound (r x) (A x) (a x) :=
  computable_mul_height_and_lattice_definitions hr
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) hr) (computable_nat_succ ha))
     (computable_nat_succ
      (computable_add_height_and_lattice_definitions
       (computable_mul_height_and_lattice_definitions (Computable.const 3)
        (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_nat_succ hr) hA)
         (computable_add_height_and_lattice_definitions (computable_nat_succ (Computable.const 1)) (Computable.const 2))))
       (computable_mul_height_and_lattice_definitions
        (computable_mul_height_and_lattice_definitions (Computable.const 2) (computable_pow_height_and_lattice_definitions hr (Computable.const 2)))
        (computable_add_height_and_lattice_definitions (Computable.const 2) hA)))))

private theorem computable_linear_r_b_bound {r b : α → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable fun x => linear_r_b_bound (r x) (b x) :=
  computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 18) (computable_nat_succ hr)) (computable_nat_succ hb)

private theorem computable_scaled_cubic_bound {r A a b : α → ℕ} (hr : Computable r)
    (hA : Computable A) (ha : Computable a) (hb : Computable b) :
    Computable fun x => scaled_cubic_bound (r x) (A x) (a x) (b x) :=
  computable_nat_succ
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 6) (computable_cubic_r_A_a_bound hr hA ha))
     (computable_nat_succ hb))

private theorem computable_C_eval_at_tower {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {s J : α → ℕ}
    (hs : Computable s) (left_kernel_of_one_minus_eps : Computable J) : Computable fun x => C_eval_at_tower C (s x) (J x) :=
  computable_add_height_and_lattice_definitions (hC.comp (left_kernel_of_one_minus_eps.pair ((computable_pow_height_and_lattice_definitions left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps).pair (hs.pair (Computable.const 0)))))
    (computable_mul_height_and_lattice_definitions left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps)

private theorem computable_exponential_C_bound {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r a J : α → ℕ}
    (hr : Computable r) (ha : Computable a) (left_kernel_of_one_minus_eps : Computable J) :
    Computable fun x => exponential_C_bound C (r x) (a x) (J x) := by
  have hi : Computable fun p : α × ℕ => p.2 := Computable.snd
  have hJ' : Computable fun p : α × ℕ => J p.1 := left_kernel_of_one_minus_eps.comp Computable.fst
  have hsum : Computable fun x => ∑ i ∈ range (r x + 1), C_eval_at_tower C i (J x) :=
    finite_sum_computable (t := fun x i => C_eval_at_tower C i (J x))
      (computable_C_eval_at_tower hC hi hJ') (computable_nat_succ hr)
  exact computable_add_height_and_lattice_definitions
          (computable_pow_height_and_lattice_definitions (Computable.const 3)
           (computable_add_height_and_lattice_definitions
            (computable_add_height_and_lattice_definitions (Computable.const 4)
             (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 2) left_kernel_of_one_minus_eps) left_kernel_of_one_minus_eps)) hsum))
          (computable_pow_height_and_lattice_definitions (computable_nat_succ left_kernel_of_one_minus_eps)
           (computable_mul_height_and_lattice_definitions (Computable.const 2) (computable_nat_succ ha)))

private theorem computable_composition_of_five_args {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r A a b z : α → ℕ}
    (hr : Computable r) (hA : Computable A) (ha : Computable a) (hb : Computable b)
    (hz : Computable z) :
    Computable fun x => composite_exponential_bound C (r x) (A x) (a x) (b x) (z x) :=
  computable_add_height_and_lattice_definitions
    (computable_add_height_and_lattice_definitions
     (computable_add_height_and_lattice_definitions
      (computable_exponential_C_bound hC hr ha (computable_scaled_cubic_bound hr hA ha hb))
      (computable_pow_height_and_lattice_definitions hz (computable_mul_height_and_lattice_definitions (Computable.const 2) (computable_nat_succ ha))))
     (computable_pow_height_and_lattice_definitions
      (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 6) (computable_nat_succ hb))
       (computable_add_height_and_lattice_definitions (computable_cubic_r_A_a_bound hr hA ha)
        (computable_mul_height_and_lattice_definitions hr (computable_scaled_cubic_bound hr hA ha hb)))) (computable_nat_succ ha)))
    (computable_scaled_cubic_bound hr hA ha hb)

private theorem computability_of_five_arg_recursive_bound {n e H a b : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) (ha : Computable a) (hb : Computable b) :
    Computable fun x => recursive_bound_with_b (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      recursive_bound_with_b p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have g_at_base : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have eta2_over_eta3_cubed : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g_at_base.comp mt
    have double_poly_map := g1.comp mt
    have implication_chain_3 := g2.comp mt
    have galois_division_valuation := eta2_over_eta3_cubed.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := g_at_base.comp st
    have s2 := g1.comp st
    have main_theorem_chain_2_main_implication_chains := g2.comp st
    have main_theorem_chain_3_main_implication_chains := eta2_over_eta3_cubed.comp st
    have hypotheses_implication_chain : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_recursive_function
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => recursive_bound_with_b n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.1)
      (m := fun n x => (x.1, tower_exponential_bound_local_density_root_counting (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        4 * (x.2.2.2 + 1) * recursive_sum_bound (n + 1) 2 x.1 (tower_exponential_bound_local_density_root_counting (n + 1) x.1 x.2.1) x.2.2.1 +
        4 * (x.2.2.2 + 1) * recursive_sum_bound (n + 1) 2 (augmented_degree_bound x.1)
          (product_degree_iterated_bound n x.1 (tower_exponential_bound_local_density_root_counting (n + 1) x.1 x.2.1)) x.2.2.1 +
        linear_r_b_bound x.1 (4 * x.2.2.2 + 3))
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g1
    · exact Computable.pair m1
              (Computable.pair (computable_euler_phi (computable_nat_succ m0) m1 double_poly_map)
               (Computable.pair implication_chain_3
                (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 4) galois_division_valuation) (Computable.const 3))))
    · exact computable_add_height_and_lattice_definitions
              (computable_add_height_and_lattice_definitions
               (computable_add_height_and_lattice_definitions hypotheses_implication_chain
                (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 4) (computable_nat_succ main_theorem_chain_3_main_implication_chains))
                 (computable_recursive_sum_bound (computable_nat_succ s0) (Computable.const 2) s1
                  (computable_euler_phi (computable_nat_succ s0) s1 s2) main_theorem_chain_2_main_implication_chains)))
               (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 4) (computable_nat_succ main_theorem_chain_3_main_implication_chains))
                (computable_recursive_sum_bound (computable_nat_succ s0) (Computable.const 2)
                 (computable_augmented_degree_bound s1)
                 (computable_product_degree_iterated_bound s0 s1 (computable_euler_phi (computable_nat_succ s0) s1 s2))
                 main_theorem_chain_2_main_implication_chains)))
              (computable_linear_r_b_bound s1
               (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 4) main_theorem_chain_3_main_implication_chains) (Computable.const 3)))
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

private theorem computability_of_six_arg_recursive_bound_with_C {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {n e H a b : α → ℕ}
    (hn : Computable n) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hb : Computable b) : Computable fun x => recursive_bound_with_C C (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      recursive_bound_with_C C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have g_at_base : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have eta2_over_eta3_cubed : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := g_at_base.comp mt
    have double_poly_map := g1.comp mt
    have implication_chain_3 := g2.comp mt
    have galois_division_valuation := eta2_over_eta3_cubed.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := g_at_base.comp st
    have s2 := g1.comp st
    have main_theorem_chain_2_main_implication_chains := g2.comp st
    have main_theorem_chain_3_main_implication_chains := eta2_over_eta3_cubed.comp st
    have hypotheses_implication_chain : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_recursive_function
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => recursive_bound_with_C C n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun _ => 0)
      (m := fun n x => (x.1, tower_exponential_bound_local_density_root_counting (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        recursive_sum_bound_z (n + 1) 2 x.1 (tower_exponential_bound_local_density_root_counting (n + 1) x.1 x.2.1) x.2.2.1
          (recursive_bound_with_b (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        recursive_sum_bound_z (n + 1) 2 (augmented_degree_bound x.1)
          (product_degree_iterated_bound n x.1 (tower_exponential_bound_local_density_root_counting (n + 1) x.1 x.2.1)) x.2.2.1
          (recursive_bound_with_b (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        composite_exponential_bound C x.1 (x.1 + 1) x.2.2.1 (4 * x.2.2.2 + 3)
          (recursive_bound_with_b (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        (x.1 + 1) ^ (n + 1) * tower_exponential_bound_local_density_root_counting (n + 1) x.1 x.2.1 + 2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair m1
              (Computable.pair (computable_euler_phi (computable_nat_succ m0) m1 double_poly_map)
               (Computable.pair implication_chain_3
                (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 4) galois_division_valuation) (Computable.const 3))))
    · exact computable_add_height_and_lattice_definitions
              (computable_add_height_and_lattice_definitions
               (computable_add_height_and_lattice_definitions
                (computable_add_height_and_lattice_definitions
                 (computable_add_height_and_lattice_definitions hypotheses_implication_chain
                  (computable_recursive_sum_bound_z (computable_nat_succ s0) (Computable.const 2) s1
                   (computable_euler_phi (computable_nat_succ s0) s1 s2) main_theorem_chain_2_main_implication_chains
                   (computability_of_five_arg_recursive_bound (computable_nat_succ s0) s1 s2 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains)))
                 (computable_recursive_sum_bound_z (computable_nat_succ s0) (Computable.const 2)
                  (computable_augmented_degree_bound s1)
                  (computable_product_degree_iterated_bound s0 s1 (computable_euler_phi (computable_nat_succ s0) s1 s2))
                  main_theorem_chain_2_main_implication_chains (computability_of_five_arg_recursive_bound (computable_nat_succ s0) s1 s2 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains)))
                (computable_composition_of_five_args hC s1 (computable_nat_succ s1) main_theorem_chain_2_main_implication_chains
                 (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 4) main_theorem_chain_3_main_implication_chains) (Computable.const 3))
                 (computability_of_five_arg_recursive_bound (computable_nat_succ s0) s1 s2 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains)))
               (computable_mul_height_and_lattice_definitions (computable_pow_height_and_lattice_definitions (computable_nat_succ s1) (computable_nat_succ s0))
                (computable_euler_phi (computable_nat_succ s0) s1 s2))) (Computable.const 2)
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

theorem computability_of_X0_from_C : computable_X0_from_C := by
  intro C hC
  have q0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have q_bracket_bound : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have pm_identity : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ev_negation_identity : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have four_arg_typed_product : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1 :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have field_extension_rational_function_closure : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2 :=
    Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact computable_add_height_and_lattice_definitions
          (computability_of_six_arg_recursive_bound_with_C hC q0 q_bracket_bound pm_identity four_arg_typed_product
           (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 3) field_extension_rational_function_closure) (Computable.const 2)))
          (computable_pow_height_and_lattice_definitions
           (computable_nat_succ
            (computable_mul_height_and_lattice_definitions
             (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 6) q0) (computable_nat_succ field_extension_rational_function_closure))
             (computable_pow_height_and_lattice_definitions (Computable.const 4)
              (computable_mul_height_and_lattice_definitions ev_negation_identity
               (computability_of_five_arg_recursive_bound q0 q_bracket_bound pm_identity four_arg_typed_product
                (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 3) field_extension_rational_function_closure) (Computable.const 2)))))))
           (computable_nat_succ four_arg_typed_product))

end valuation_height_bounds_4.residue_field_derivations
