import Proofs.multilinear_constraint_system
import Proofs.degree_bound_specialization
import Proofs.sparse_predicate_algebra
import Proofs.homogeneous_poly_height_bound
import Proofs.smooth_height_number_field_lifts
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace parametrization_bound_main_framework.bounded_elimination_multilinear
open MvPolynomial Sum hilbert_function_degree_bounds hilbert_function_degree_bounds.C hilbert_function_degree_bounds.C.approximation_maps_construction bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.option_elimination_reduction
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation height_smul_invariant_reduction_valuation_roth height_pow_reduction_valuation_roth height_const_zero abs_log_height_nonneg)
open Fintype (card)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
noncomputable section
variable {γ ι α β σ : Type} [Fintype γ] [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] {g d δ t n : ℕ} {H : ℝ}
theorem one_2 {P : algebraic_dependence_evaluation (Option γ)} {c : γ → dual_algebraic_closure_Q} (l : card γ ≤ g) (vec_val_pair : invariant_under_equivalence g P) (H1 : 1 ≤ H) (hc : ∀ j, weighted_sum_sieve_parameters_and_approximation ![1, c j] ≤ H) {a : dual_algebraic_closure_Q}
    (h : P dual_algebraic_closure_Q fun o => o.elim a c) : ∃ b, weighted_sum_sieve_parameters_and_approximation ![1, b] ≤ (T 6 g : ℕ) * H ∧ P dual_algebraic_closure_Q fun o => o.elim b c := by
  by_cases al : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra dual_algebraic_closure_Q Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap dual_algebraic_closure_Q Ω (c j)) → IsAlgebraic dual_algebraic_closure_Q a
  · obtain ⟨S, -, s1, s2⟩ := main_assembly γ g P c H l vec_val_pair H1 hc al
    exact ⟨a, s1 _ (s2 _ h), h⟩
  simp only [not_forall] at al
  obtain ⟨Ω, _, _, _, b, p, tr⟩ := al
  obtain ⟨μ, m1, rho_inv_mul_eq_one, implication_chain_14⟩ := gen vec_val_pair c tr
  obtain ⟨m, galois_division_valuation⟩ := poly_roots_set.exists_nonvanishing_integer_point_option_eval_logheight (L := dual_algebraic_closure_Q) rho_inv_mul_eq_one (poly_roots_set.option_eval_degree_bound.trans m1.1)
  have u : aux_bound_exp g g + 1 ≤ T 6 g := T_inequality_via_sum_indices 5 0 ((degree_bound_shift_lemma (Le.le_of_le_R (j := 0) ((Nat.add_le_add_left (by omega) g).trans
    (iterate_ge_self_approximation_growth_bounds 0 _)))).add Le.le_of_le_default)
  exact ⟨_, (height_nat_bound_polynomial_degree_height_tower m).trans (le_trans (by exact_mod_cast (Nat.succ_le_of_lt m.2).trans u)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) H1)), (implication_chain_14 dual_algebraic_closure_Q _ galois_division_valuation).2 p⟩
theorem bounded_solution_existence_bounded_elimination_multilinear {P : algebraic_dependence_evaluation (γ ⊕ ι)} {c : γ → dual_algebraic_closure_Q} (l : card γ + card ι ≤ g) (vec_val_pair : invariant_under_equivalence g P) (H1 : 1 ≤ H) (hc : ∀ j, weighted_sum_sieve_parameters_and_approximation ![1, c j] ≤ H)
    {x : ι → dual_algebraic_closure_Q} (one_point_to_k : P dual_algebraic_closure_Q (Sum.elim c x)) : ∃ y, P dual_algebraic_closure_Q (Sum.elim c y) ∧ ∀ i, weighted_sum_sieve_parameters_and_approximation ![1, y i] ≤ (T 10 g : ℕ) * H := by
  classical
  have H0 := zero_le_one.trans H1
  have b : T 6 (g + g) ^ g ≤ T 10 g := T_inequality_via_sum_indices 10 0 ((((Le.le_of_le_R (j := 0) (shifted_iterate_le_self 0 g)).add (.le_of_le_R (shifted_iterate_le_self 0 g))).T 6).pow (.le_of_le_R (shifted_iterate_le_self 0 g)))
  have box_power : 1 ≤ T 6 (g + g) := le_trans (by norm_num) (shifted_iterate_satisfies_predicate 6 _)
  generalize hB : T 6 (g + g) = B at b box_power
  have symmetry_condition : (1 : ℝ) ≤ B := Nat.one_le_cast.2 box_power
  have k : ∀ J : Finset ι, ∃ v u : ι → dual_algebraic_closure_Q, (∀ j, weighted_sum_sieve_parameters_and_approximation ![1, v j] ≤ B ^ J.card * H) ∧
      P dual_algebraic_closure_Q (Sum.elim c fun j => if j ∈ J then v j else u j) := fun J => by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => (0 : ℕ), x, fun _ => (height_nat_bound_polynomial_degree_height_tower 0).trans (by simpa using H1), by simpa using one_point_to_k⟩
    | insert i J n ih =>
      obtain ⟨v, u, h, s⟩ := ih
      rw [Finset.card_insert_of_notMem n, pow_succ', mul_assoc]
      have t1 : H ≤ B ^ J.card * H := le_mul_of_one_le_left H0 (one_le_pow₀ symmetry_condition)
      generalize (B : ℝ) ^ J.card * H = H' at h t1 ⊢
      obtain ⟨a, a1, w, a2⟩ := one_2 (g := g + g) (c := Sum.elim c v) (a := u i) (P := fun Ω _ p => ∃ w : ι → Ω, P Ω (Sum.elim
          (fun j => p (some (inl j))) fun j => if j = i then p none else if j ∈ J then p (some (inr j)) else w j))
        (by rw [Fintype.card_sum]; omega) (rel_iff_char_equiv.mono (show g + card ι ≤ g + g by omega) (rel_iff_char_equiv.iff (fun Ω _ p => exists_congr fun u =>
          (congrArg (P Ω) (_root_.funext fun j => by
            rcases j with j | j
            · rfl
            · simp only [Function.comp_apply, elim_inr]; split_ifs <;> rfl)).to_iff)
          (rel_iff_char_equiv.ex (rel_iff_char_equiv.multi_poly_index_map (γ' := Option (γ ⊕ ι) ⊕ ι) (Sum.elim (fun j => inl (some (inl j)))
            fun j => if j = i then inl none else if j ∈ J then inl (some (inr j)) else inr j) vec_val_pair)))) (H1.trans t1)
        (by rintro (j | j); exacts [(hc j).trans t1, h j])
        ⟨u, (congrArg (fun z => P dual_algebraic_closure_Q (Sum.elim c z)) (_root_.funext fun j => by by_cases z : j = i <;> simp [z, n])).mp s⟩
      refine ⟨fun j => if j = i then a else v j, w, fun j => ?_, (congrArg (fun z => P dual_algebraic_closure_Q (Sum.elim c z)) (_root_.funext fun j => ?_)).mp a2⟩
      · beta_reduce
        split_ifs
        exacts [hB ▸ a1, (h j).trans (le_mul_of_one_le_left (H0.trans t1) symmetry_condition)]
      by_cases z : j = i <;> simp [z]
  obtain ⟨v, u, h, s⟩ := k Finset.univ
  refine ⟨v, by simpa using s, fun j => (h j).trans (mul_le_mul_of_nonneg_right ?_ H0)⟩
  exact_mod_cast (Nat.pow_le_pow_right box_power (by rw [Finset.card_univ]; omega)).trans b
theorem scale_gl_by_unit {v : α → dual_algebraic_closure_Q} (h : weighted_sum_sieve_parameters_and_approximation v ≤ H) : ∃ s : dual_algebraic_closure_Q, s ≠ 0 ∧ ∀ i, weighted_sum_sieve_parameters_and_approximation ![1, (s • v) i] ≤ H := by
  by_cases z : v = 0
  · exact ⟨1, one_ne_zero, fun i => le_trans (by simpa [z, trivial_iteration_bounds.S] using trivial_iteration_bounds.S.zero_2 (H := H)) ((abs_log_height_nonneg v).trans h)⟩
  obtain ⟨m, m0⟩ := Function.ne_iff.1 z
  refine ⟨(v m)⁻¹, inv_ne_zero m0, fun i => le_trans (le_of_eq (congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext fun k => ?_)))
    ((trivial_iteration_bounds.sub_2 ((v m)⁻¹ • v) ![m, i]).trans ((height_smul_invariant_reduction_valuation_roth v (inv_ne_zero m0)).trans_le h))⟩
  fin_cases k
  exacts [(inv_mul_cancel₀ m0).symm, rfl]

variable [DecidableEq ι] [DecidableEq β] (a₀ : α)
def diagonal_structure {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ good_data_structure_galois_lattice_torsion ι α β δ t → R) : ((β × β) ⊕ (ι × ι)) ⊕ σ × ((ι × α) ⊕ (ι × ι) ⊕ ι) → R :=
  Sum.elim (mu_prime_at_base a₀ (z ∘ inr)) fun p => E a₀ (z ∘ inr) (fun a => z (inl (p.1, inl a))) (fun l => z (inl (p.1, inr (inl l))))
    (fun l => z (inl (p.1, inr (inr l)))) p.2
theorem aeval_index_map_compat {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ good_data_structure_galois_lattice_torsion ι α β δ t → R) (k) :
    aeval z (diagonal_structure a₀ (X : _ → MvPolynomial _ ℤ) k) = diagonal_structure a₀ z k := by
  rcases k with k | k <;> simp only [diagonal_structure, elim_inl, elim_inr, commute_f_with_iterated_map, constraint_E_commutes_with_ring_map, Function.comp_def, aeval_X]
theorem card_fin_func_bound (h : card ι ≤ n) (hd : d ≤ n) (n0 : 0 < n) : card (Fin d → ι) ≤ n ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right n0 hd)
theorem poly_coeff_height_bound (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) (k) :
    bounded_height_number_field_conditions (4 * (n ^ n + (n + 2) * (n + 2))) (diagonal_structure (σ := σ) (ι := ι) (β := β) (δ := δ) (t := t) a₀ X k) := by
  have i : ∀ (p : Prop) [Decidable p] g, bounded_height_number_field_conditions g (if p then 1 else 0 : MvPolynomial (σ × (α ⊕ β ⊕ β) ⊕ good_data_structure_galois_lattice_torsion ι α β δ t) ℤ) :=
    fun p _ g => by split_ifs; exacts [monotone_in_degree_ball_containment_valuation_properties g.zero_le valuation_one_ball_containment_valuation_properties, busemann_b_zero_left]
  have u : ∀ a (q : β → σ × (α ⊕ β ⊕ β) ⊕ good_data_structure_galois_lattice_torsion ι α β δ t) j, bounded_height_number_field_conditions (n + 2) (psi_alpha a (X ∘ inr) (fun l => X (q l)) j) := fun a q j =>
    monotone_in_degree_ball_containment_valuation_properties (by omega) (valuation_finsum_finprod fun l => valuation_mul_ball_containment_valuation_properties (X_degree_one _) (X_degree_one _)).1
  have w : ∀ {d} (c : (Fin d → ι) → σ × (α ⊕ β ⊕ β) ⊕ good_data_structure_galois_lattice_torsion ι α β δ t) v, d ≤ n → (∀ j, bounded_height_number_field_conditions (n + 2) (v j)) →
      bounded_height_number_field_conditions (n ^ n + (n + 2) * (n + 2)) (eval_option_pl_u (fun ω => X (c ω)) v) := fun {d} c v l ratio_le_sum_cross =>
    monotone_in_degree_ball_containment_valuation_properties (by have := card_fin_func_bound h l n0; rw [Fintype.card_fin]; nlinarith) (valuation_finsum_finprod fun ω => valuation_mul_ball_containment_valuation_properties (X_degree_one _) (valuation_finsum_finprod fun k => ratio_le_sum_cross _).2).1
  generalize n ^ n = N at w ⊢
  rcases k with (⟨l, l'⟩ | ⟨l, l'⟩) | ⟨s, ⟨l, l'⟩ | ⟨l, l'⟩ | l⟩
  · exact monotone_in_degree_ball_containment_valuation_properties (by have := Nat.mul_le_mul h ha; rw [Fintype.card_prod]; nlinarith) (valuation_sub_ball_containment_valuation_properties (valuation_finsum_finprod fun p => valuation_mul_ball_containment_valuation_properties (X_degree_one _) (X_degree_one _)).1 (i _ _))
  · exact monotone_in_degree_ball_containment_valuation_properties (by nlinarith) (valuation_sub_ball_containment_valuation_properties (valuation_finsum_finprod fun p => valuation_mul_ball_containment_valuation_properties (X_degree_one _) (X_degree_one _)).1 (i _ _))
  · exact monotone_in_degree_ball_containment_valuation_properties (by nlinarith) (valuation_sub_ball_containment_valuation_properties (valuation_mul_ball_containment_valuation_properties (X_degree_one _) (u _ _ _)) (valuation_mul_ball_containment_valuation_properties (X_degree_one _) (u _ _ _)))
  · exact monotone_in_degree_ball_containment_valuation_properties (by nlinarith) (valuation_sub_ball_containment_valuation_properties (valuation_mul_ball_containment_valuation_properties (w _ _ hd (u _ _)) (u _ _ _)) (valuation_mul_ball_containment_valuation_properties (w _ _ hd (u _ _)) (u _ _ _)))
  · exact monotone_in_degree_ball_containment_valuation_properties (by nlinarith) (valuation_sub_ball_containment_valuation_properties (g := 3 * (N + (n + 2) * (n + 2))) (monotone_in_degree_ball_containment_valuation_properties (by nlinarith) (valuation_pow_ball_containment_valuation_properties (u _ _ _) _))
      (monotone_in_degree_ball_containment_valuation_properties (by nlinarith) (valuation_finsum_finprod fun j => valuation_mul_ball_containment_valuation_properties (w _ _ ht (u _ _)) (w _ _ hd (u _ _))).1))
theorem parameter_q_positive : 4 * (n ^ n + (n + 2) * (n + 2)) ≤ T 9 n ∧ 4 * ((n + 2) * (n + 2) * (n ^ n + (n + 2))) ≤ T 9 n := by
  have r : ∀ j, Le j (T 0 n) (n + 2) := fun j => .le_of_le_R ((Nat.add_le_add_left (by omega) n).trans (iterate_ge_self_approximation_growth_bounds 0 _))
  have r' : Le 2 (T 0 n) (n ^ n) := (Le.le_of_le_R (j := 0) (shifted_iterate_le_self 0 n)).pow (.le_of_le_R (shifted_iterate_le_self 0 n))
  exact ⟨T_inequality_via_sum_indices 4 0 ((Le.le_of_le_default (j := 3) (a := 4)).mul (r'.add ((r 1).mul (r 1)))),
    T_inequality_via_sum_indices 5 0 ((Le.le_of_le_default (j := 4) (a := 4)).mul (((r 2).mul (r 2)).mul (r'.add (r 2))))⟩
theorem sum_type_cardinality_bound (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) :
    card (σ × (α ⊕ β ⊕ β)) + card (good_data_structure_galois_lattice_torsion ι α β δ t) ≤ T 9 n := by
  refine le_trans ?_ parameter_q_positive.2
  have a := card_fin_func_bound h hd n0
  have b := card_fin_func_bound h ht n0
  simp only [Fintype.card_prod, Fintype.card_sum]
  generalize n ^ n = N at a b ⊢
  calc _ ≤ n * (n + (n + n)) + (n * (n * n) + (n * (n * n) + (n * n + (n * N + n * (n * N))))) := by gcongr
    _ ≤ _ := by ring_nf; omega
theorem vanishing_implies_trivial (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) :
    invariant_under_equivalence (T 9 n) fun Ω _ (z : σ × (α ⊕ β ⊕ β) ⊕ good_data_structure_galois_lattice_torsion ι α β δ t → Ω) => ∀ k, diagonal_structure a₀ z k = 0 := by
  classical
  refine rel_iff_char_equiv.iff (fun Ω _ z => ?_) (common_zero_degree_bound (R := Finset.univ.image (diagonal_structure a₀ X)) fun r m => ?_)
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, aeval_index_map_compat]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
    exact monotone_in_degree_ball_containment_valuation_properties parameter_q_positive.1 (poly_coeff_height_bound a₀ h ha hb hd ht n0 k)
theorem reindexing_vanishing_decomposition {R : Type} [CommRing R] (p : σ → α → R) (q q' : σ → β → R) (y : good_data_structure_galois_lattice_torsion ι α β δ t → R) :
    (∀ k, diagonal_structure a₀ (Sum.elim (fun k => Sum.elim (p k.1) (Sum.elim (q k.1) (q' k.1)) k.2) y) k = 0) ↔
      (∀ k, mu_prime_at_base a₀ y k = 0) ∧ ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0 := Sum.forall.trans (and_congr .rfl Prod.forall)
theorem bounded_cover_monotone (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) (H1 : 1 ≤ H)
    {p : σ → α → dual_algebraic_closure_Q} {q q' : σ → β → dual_algebraic_closure_Q} (hp : ∀ s, weighted_sum_sieve_parameters_and_approximation (p s) ≤ H) (hq : ∀ s, weighted_sum_sieve_parameters_and_approximation (q s) ≤ H) (hq' : ∀ s, weighted_sum_sieve_parameters_and_approximation (q' s) ≤ H)
    {y : good_data_structure_galois_lattice_torsion ι α β δ t → dual_algebraic_closure_Q} (e0 : ∀ k, mu_prime_at_base a₀ y k = 0) (e : ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) : ∃ y : good_data_structure_galois_lattice_torsion ι α β δ t → dual_algebraic_closure_Q,
      (∀ k, mu_prime_at_base a₀ y k = 0) ∧ (∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) ∧ ∀ i, weighted_sum_sieve_parameters_and_approximation ![1, y i] ≤ (T 20 n : ℕ) * H := by
  choose a a0 a1 using fun s => scale_gl_by_unit (hp s)
  choose b index_three box_power using fun s => scale_gl_by_unit (hq s)
  choose c c0 c1 using fun s => scale_gl_by_unit (hq' s)
  have w := reindexing_vanishing_decomposition (ι := ι) (δ := δ) (t := t) a₀ (fun s => a s • p s) (fun s => b s • q s) fun s => c s • q' s
  obtain ⟨z, term_one_x, total_scale⟩ := bounded_solution_existence_bounded_elimination_multilinear (sum_type_cardinality_bound h ha hb hd ht hs n0) (vanishing_implies_trivial a₀ h ha hb hd ht n0) H1
    (by rintro ⟨s, i | i | i⟩; exacts [a1 s i, box_power s i, c1 s i]) ((w y).2 ⟨e0, fun s k => constraint_E_scaling_invariance a₀ y (e s k) _ _ _⟩)
  refine ⟨z, ((w z).1 term_one_x).1, fun s k => ?_, fun i => (total_scale i).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (tower_le_monotone (j := 10) (k := 9) le_rfl)) (zero_le_one.trans H1))⟩
  have := constraint_E_scaling_invariance a₀ z (((w z).1 term_one_x).2 s k) (a s)⁻¹ (b s)⁻¹ (c s)⁻¹
  rwa [inv_smul_smul₀ (a0 s), inv_smul_smul₀ (index_three s), inv_smul_smul₀ (c0 s)] at this

theorem quadratic_form_value_of_w (u : ι → dual_algebraic_closure_Q) : weighted_sum_sieve_parameters_and_approximation (fun ω : Fin d → ι => ∏ k, u (ω k)) ≤ d * weighted_sum_sieve_parameters_and_approximation u := by
  induction d with
  | zero => simpa using (height_const_zero (ι := Fin 0 → ι) 1).le
  | succ d ih =>
    have := jacobian_nonvanishing_height_bounds.ht.mul (u ∘ fun ω : Fin (d + 1) → ι => ω 0) ((fun ω : Fin d → ι => ∏ k, u (ω k)) ∘ Fin.tail)
    have a := trivial_iteration_bounds.sub_2 u fun ω : Fin (d + 1) → ι => ω 0
    have b := trivial_iteration_bounds.sub_2 (fun ω : Fin d → ι => ∏ k, u (ω k)) (Fin.tail : (Fin (d + 1) → ι) → _)
    simp only [Fin.prod_univ_succ]
    push_cast
    exact this.trans (by linarith)
theorem hensel_derivative_val_one_factorization {y : good_data_structure_galois_lattice_torsion ι α β δ t → dual_algebraic_closure_Q} {m : ℕ} (hy : ∀ i, weighted_sum_sieve_parameters_and_approximation ![1, y i] ≤ m * H) {u v : ι → dual_algebraic_closure_Q}
    (h : ∀ i, u i ^ (t + δ) = ∑ j, degree_sequence y u i j * v j) :
    δ * weighted_sum_sieve_parameters_and_approximation u ≤ card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * (m * H) + weighted_sum_sieve_parameters_and_approximation v := by
  have a := jacobian_nonvanishing_height_bounds.ht.lin (fun p => y (inr (inr (inr (inr p))))) ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd * v ∘ Prod.fst)
  have b := jacobian_nonvanishing_height_bounds.ht.mul ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd) (v ∘ Prod.fst)
  have c := trivial_iteration_bounds.sub_2 (fun ω : Fin t → ι => ∏ k, u (ω k)) (Prod.snd : ι × _ → _)
  have e := trivial_iteration_bounds.sub_2 v (Prod.fst : ι × (Fin t → ι) → _)
  have f := quadratic_form_value_of_w (d := t) u
  have k := trivial_iteration_bounds.to_int_finsupp (x := fun p => y (inr (inr (inr (inr p))))) fun p => hy _
  have l := height_pow_reduction_valuation_roth u (t + δ)
  simp only [h, degree_sequence, eval_option_pl_u, Finset.sum_mul, mul_assoc] at l
  simp only [Fintype.sum_prod_type, Pi.mul_apply, Function.comp_apply, l] at a
  push_cast at a
  linarith
theorem orbit_action {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, 2 * a n ≤ C + a (n + 1)) {m : ℕ} (l : m < n) (e : a n ≤ a m) : a 0 ≤ C := by_contra fun z => by
  have : ∀ n, C < a n := fun n => by
    induction n with
    | zero => exact not_le.1 z
    | succ n ih => linarith [h n]
  exact e.not_gt (strictMono_nat_of_lt_succ (fun n => by linarith [h n, this n]) l)

end
end parametrization_bound_main_framework.bounded_elimination_multilinear
