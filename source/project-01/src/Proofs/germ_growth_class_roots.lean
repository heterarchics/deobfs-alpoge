import Proofs.transcendental_height
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
open E291425 (degree_2 surjective_valuation_structure)
def bounded_cover_monotone (m : ℕ → ℕ) : Subfield (Germ germ_filter Φ) where
  carrier := {u | ∀ c, ∀ᶠ n in germ_filter, c * degree_2 dual_algebraic_closure_Q (germ_rep u n) ≤ m n}
  mul_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), germ_mul_eventually_mul a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (invariant_under_nonsingular_right_mult (germ_rep a n) (germ_rep b n))]
  add_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), germ_add_eventually_add a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (total_degree_add (germ_rep a n) (germ_rep b n))]
  one_mem' c := (germ_one_eventually_one (K := Φ)).mono fun n z => by rw [z, height_of_one_is_zero_germ_evaluation_and_homogeneous_polynomials]; exact Nat.zero_le _
  zero_mem' c := germ_zero_eventually_zero.mono fun n z => by rw [z, ← map_zero (algebraMap dual_algebraic_closure_Q Φ), height_of_algebra_map_is_zero]; simp
  neg_mem' {a} h c := by
    filter_upwards [h c, germ_neg_eventually_neg a] with n x z
    have := invariant_under_nonsingular_right_mult (algebraMap dual_algebraic_closure_Q Φ (-1)) (germ_rep a n)
    rw [height_of_algebra_map_is_zero, map_neg, map_one, neg_one_mul, zero_add] at this
    rw [z]; exact (Nat.mul_le_mul_left c this).trans x
  inv_mem' a h c := by filter_upwards [h c, germ_inv_eventually_inv a] with n x z using by rwa [z, height_of_inverse_eq_height]
theorem mem_bounded_growth_iff_eventually_le {m : ℕ → ℕ} {u : ℕ → Φ} : block_map Φ u ∈ bounded_cover_monotone m ↔ ∀ c, ∀ᶠ n in germ_filter, c * degree_2 dual_algebraic_closure_Q (u n) ≤ m n :=
  show (∀ c, ∀ᶠ n in germ_filter, c * degree_2 dual_algebraic_closure_Q (germ_rep (u : Germ germ_filter Φ) n) ≤ m n) ↔ _ from
    forall_congr' fun _ => eventually_congr ((germ_rep_agrees_ae u).mono fun _ h => by rw [h])
theorem polynomial_root_in_growth_class {m : ℕ → ℕ} {N : ℕ} {w : Fin (N + 1) → Germ germ_filter Φ} (h : ∀ i, w i ∈ bounded_cover_monotone m) (l : w (Fin.last N) = 1) {u}
    (e : ∑ i, w i * u ^ (i : ℕ) = 0) : u ∈ bounded_cover_monotone m := fun c => by
  have : block_map Φ (∑ i, germ_rep (w i) * germ_rep u ^ (i : ℕ)) = block_map Φ 0 := by
    simp only [map_sum, map_mul, map_pow, map_zero, show ∀ a, block_map Φ (germ_rep a) = a from germ_rep_coe_eq_id, e]
  filter_upwards [Germ.coe_eq.1 this, eventually_all.2 fun i => h i ((N + 1) * c), germ_one_eventually_one (K := Φ)] with n x y z
  rw [← l] at z
  have n0 : germ_rep (w (Fin.last N)) n ≠ 0 := z.trans_ne one_ne_zero
  have := (E291425.valuation_root_le_height_poly (k := dual_algebraic_closure_Q) (fun i => germ_rep (w i) n) (fun q => n0 (congrFun q _)) _ (by simpa using x)).trans
    (E291425.height_le_sum_valuations_derivation_conductor_valuation _ n0)
  simp only [z, div_one] at this
  have s := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => y i
  rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at s
  exact (Nat.mul_le_mul_left c (by exact_mod_cast this)).trans (Nat.le_of_mul_le_mul_left s N.succ_pos)

end height_chain_conjectures.approximation_germ_main.U
