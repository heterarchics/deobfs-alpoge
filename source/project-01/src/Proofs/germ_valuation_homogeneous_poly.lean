import Proofs.fiber_covering_root_bound
import Proofs.algebra_map_preserves
import Proofs.germ_resultant_extension
import Proofs.bounded_growth_family
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
variable {δ : ℕ} (S : ultrafilter_limit_homomorphism δ) {f : E291425.homogeneous_injective_system S.algebraic_closure_type 2}
def to_end (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.e (S.tag_of n j)
def evaluated_function (n : ℕ) (j : ℤ) : height_chain_conjectures.homogeneous_injective_system dual_algebraic_closure_Q 1 (to_end S n j) := ((S.d n).C.φ (S.tag_of n j)).map (S.d n).σ
theorem hensel_derivative_val_one_factorization (hf : S.converges_to_delta f) (j : ℤ) : ∀ᶠ n in germ_filter, 0 < to_end S n j ∧ to_end S n j ≤ δ ^ 2 ∧ to_end S n j * S.m n (j + 1) = δ * S.m n j ∧
    ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ ∀ i, bind₁ (evaluated_function S n j).F (S.ι n (j + 1) i) = C c * bind₁ (S.ι n j) (S.lift_mv_poly n (f.F i)) := by
  filter_upwards [S.index_shift_eventually j 1, hf.2] with n ⟨_, l1, sum_type_cardinality_bound⟩ b
  rw [Nat.cast_one] at l1
  obtain ⟨s1, s2, -, c, main_theorem_chain_2_main_implication_chains⟩ := (S.d n).C.step (S.tag_of n j) (by omega)
  rw [← l1] at s1 main_theorem_chain_2_main_implication_chains
  have e0 : 0 < to_end S n j := Nat.pos_of_ne_zero fun z => (Nat.mul_pos (two_pos.trans_le S.two) (S.probability_x n j).to_nat_primrec).ne'
    (s1.symm.trans (mul_eq_zero_of_left z _))
  have k : ∀ i, bind₁ (evaluated_function S n j).F (S.ι n (j + 1) i) = C ((S.d n).σ c) * bind₁ (S.ι n j) (S.lift_mv_poly n (f.F i)) := fun i => by
    have := congrArg (map (S.d n).σ) (main_theorem_chain_2_main_implication_chains i)
    rw [map_mul, map_bind₁, map_bind₁, map_C, ← b] at this
    exact this
  refine ⟨e0, s2, s1, _, fun z => one_ne_zero ((S.probability_x n (j + 1)).nz 1 fun i => ?_), k⟩
  rw [not_not.1 (mt ((evaluated_function S n j).bind_nonzero e0) (not_not.2 ((k i).trans (by rw [z, map_zero, zero_mul])))), map_zero]
theorem eventually_homogeneous_bind_identity (hf : S.converges_to_delta f) (j : ℤ) {A : hermitian_complex_structure S.algebraic_closure_type 2} {d : ℕ} (h : A.IsHomogeneous d) : ∀ᶠ n in germ_filter, ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧
    bind₁ (evaluated_function S n j).F (bind₁ (S.ι n (j + 1)) (S.lift_mv_poly n A)) = C c * bind₁ (S.ι n j) (S.lift_mv_poly n (f.pull A)) := by
  filter_upwards [hensel_derivative_val_one_factorization S hf j, S.approx_preserves_bind f.F A] with n ⟨_, _, _, c, c0, e⟩ b
  refine ⟨c ^ d, pow_ne_zero _ c0, ?_⟩
  rw [show S.lift_mv_poly n (f.pull A) = _ from b, bind₁_bind₁, bind₁_bind₁, funext e, map_pow]
  exact E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 (S.specialization_preserves_homogeneity h n) (C c) _
theorem sigma_tendsto_at_top (hf : S.converges_to_delta f) (u : S.unbounded_integral_degree) (j : ℤ) : ∀ K, ∀ᶠ n in germ_filter, K ≤ S.m n j := by
  have := S.two
  induction j using Int.induction_on with
  | zero => exact u.eventually_ge_atTop
  | succ i ih => exact fun K => ((ih (δ * K)).and (hensel_derivative_val_one_factorization S hf i)).mono fun n ⟨a, _, b, c, _⟩ =>
      Nat.le_of_mul_le_mul_left (c := δ ^ 2) (by nlinarith [Nat.mul_le_mul_right (S.m n (i + 1)) b]) (by positivity)
  | pred i ih =>
    intro K
    filter_upwards [ih (δ * K), hensel_derivative_val_one_factorization S hf (-i - 1)] with n a ⟨b, _, c, _⟩
    rw [sub_add_cancel] at c
    exact Nat.le_of_mul_le_mul_left (c := δ) (a.trans ((Nat.le_mul_of_pos_left _ b).trans_eq c)) (by omega)
theorem valuation_aeval_bounded_by_height_pow (j : ℤ) (a : place_type_measure_minkowski_constructions) : ∀ᶠ n in germ_filter, to_int_finsupp n (S.p j a) = scaled_y0 (S.ι n j) (a.at n).rep :=
  (eventually_all.2 fun i => germ_rep_agrees_ae fun n => scaled_y0 (S.ι n j) (a.at n).rep i).mono fun _ => funext
theorem primrec_list_int_get {j : ℤ} {a : place_type_measure_minkowski_constructions} {A : hermitian_complex_structure S.algebraic_closure_type 2} :
    aeval (S.p j a) A = 0 ↔ ∀ᶠ n in germ_filter, eval (a.at n).rep (bind₁ (S.ι n j) (S.lift_mv_poly n A)) = 0 :=
  S.aeval_vanishing_from_eval.trans (eventually_congr ((valuation_aeval_bounded_by_height_pow S j a).mono fun n h => by rw [h, eval_bind_one_eq_ev_compose]; rfl))
theorem phi_j_a_at_n_eq (j : ℤ) (a : place_type_measure_minkowski_constructions) : ∀ᶠ n in germ_filter, (S.φ j a).at n = map_subst_x (evaluated_function S n j) (a.at n) := germ_rep_agrees_ae _
theorem phi_j_a_eq_iff_eventually {j : ℤ} {a b : place_type_measure_minkowski_constructions} : S.φ j a = b ↔ ∀ᶠ n in germ_filter, map_subst_x (evaluated_function S n j) (a.at n) = b.at n :=
  germ_eq_iff_ae_rep_eq.trans (eventually_congr ((phi_j_a_at_n_eq S j a).mono fun _ h => Eq.congr_left h))
theorem wronskian_equals_partial_derivative_determinant (f : E291425.homogeneous_injective_system S.algebraic_closure_type 2) : ∀ᶠ n in germ_filter, S.lift_mv_poly n f.to_matrix = (of fun i j => pderiv j (S.lift_mv_poly n (f.F i))).det := by
  choose P hP using fun i => germ_poly_is_map_of_nat_poly (map (algebraMap S.algebraic_closure_type Q) (f.F i))
  filter_upwards [trunc_commutes_with_map_from_nat_poly (of fun i j => pderiv j (P i)).det, eventually_all.2 fun i => trunc_commutes_with_map_from_nat_poly (P i)] with n a b
  rw [map_commutes_with_pderiv_determinant, map_commutes_with_pderiv_determinant] at a
  simp only [hP] at a b
  simp only [← b] at a
  exact (congrArg (swap_sum_components n) (map_commutes_with_pderiv_determinant _ f.F)).trans a
theorem exists_finite_set_containing_iterates (f : E291425.homogeneous_injective_system S.algebraic_closure_type 2) (A B : hermitian_complex_structure S.algebraic_closure_type 2) : ∃ s : Finset Q, ∀ u,
    closure_under_ops_analytic_closure_operations (Subfield.closure s) (map (algebraMap S.algebraic_closure_type Q) (f.pull^[u] A)) ∧
      closure_under_ops_analytic_closure_operations (Subfield.closure s) (map (algebraMap S.algebraic_closure_type Q) (f.pull^[u] B)) := by
  have e : ∀ (s : Finset Q) (P : hermitian_complex_structure Q 2), P.coeffs ⊆ s → closure_under_ops_analytic_closure_operations (Subfield.closure s) P := fun s P h α => by
    by_cases z : P.coeff α = 0
    exacts [z ▸ zero_mem _, Subfield.subset_closure (h (coeff_mem_coeffs α z))]
  refine ⟨(Finset.univ.biUnion fun i => (map (algebraMap S.algebraic_closure_type Q) (f.F i)).coeffs) ∪
    ((map (algebraMap S.algebraic_closure_type Q) A).coeffs ∪ (map (algebraMap S.algebraic_closure_type Q) B).coeffs), fun u => ?_⟩
  induction u with
  | zero => exact ⟨e _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
      e _ _ (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  | succ u ih =>
    simp only [Function.iterate_succ_apply', show ∀ P, f.pull P = bind₁ f.F P from fun _ => rfl, map_bind₁]
    refine ih.imp (bind1_preserves_subfield_membership fun i => ?_) (bind1_preserves_subfield_membership fun i => ?_) <;> exact e _ _ ((Finset.subset_biUnion_of_mem
      (fun i => (map (algebraMap S.algebraic_closure_type Q) (f.F i)).coeffs) (Finset.mem_univ i)).trans Finset.subset_union_left)
theorem N_j_criterion (hf : S.converges_to_delta f) (u : S.unbounded_integral_degree) {small_height_approximation : ℤ → ℕ → Finset poly_q} {finite_cover_structure : ℤ → ℕ → poly_q → Finset poly_q}
    (ln : ∀ j, ∀ᶠ n in germ_filter, fiber_structure (map_subst_x (evaluated_function S n j)) (to_end S n j) (small_height_approximation j n) (finite_cover_structure j n))
    (P : ℕ → ℤ → ℕ → poly_q → Prop) (c₀ : ℕ)
    (h0 : ∀ v j, ∀ᶠ n in germ_filter, ∃ T : Finset poly_q, T.card ≤ c₀ * S.m n j ∧ ∀ a, P v j n a → a ∈ T)
    (h1 : ∀ v j, ∀ᶠ n in germ_filter, ∀ a, P v (j + 1) n (map_subst_x (evaluated_function S n j) a) → P (v + 1) j n a) (j : ℤ) :
    S.N j {a | ∀ᶠ n in germ_filter, P 0 j n (a.at n)} := by
  have key : ∀ w v j, ∃ K, ∀ᶠ n in germ_filter, ∃ T : Finset poly_q, T.card * δ ^ w ≤ c₀ * S.m n j + K ∧ ∀ a, P v j n a → a ∈ T := by
    intro w
    induction w with
    | zero => exact fun v j => ⟨0, by simpa using h0 v j⟩
    | succ w ih =>
      intro v j
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
      obtain ⟨K, h⟩ := ih (v + 1) i
      refine ⟨K * δ + 2 * δ ^ 2 * δ ^ (w + 1), ?_⟩
      filter_upwards [h, ln i, h1 v i, hensel_derivative_val_one_factorization S hf i] with n ⟨T, t1, t2⟩ l p ⟨e0, e1, e2, _⟩
      obtain ⟨T', s1, s2⟩ := l.N_j_criterion T
      refine ⟨T', Nat.le_of_mul_le_mul_left ?_ e0, fun b x => s2 b fun a y => t2 a (p a (y ▸ x))⟩
      generalize to_end S n i = e at e0 e1 e2 s1
      calc _ = e * T'.card * δ ^ (w + 1) := by ring
        _ ≤ (T.card + e * (2 * δ ^ 2)) * δ ^ (w + 1) := by gcongr; exact s1.trans (by gcongr)
        _ = T.card * δ ^ w * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ ≤ (c₀ * S.m n i + e * K) * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by
          gcongr; exact t1.trans (by gcongr; exact Nat.le_mul_of_pos_left _ e0)
        _ = c₀ * (δ * S.m n i) + e * (K * δ + 2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ = _ := by rw [← e2]; ring
  intro c
  obtain ⟨K, h⟩ := key (c * (c₀ + 1)) 0 j
  obtain ⟨T, h⟩ := h.choice
  refine ⟨T, (h.and (sigma_tendsto_at_top S hf u j K)).mono fun n ⟨a, b⟩ => Nat.le_of_mul_le_mul_left (c := c₀ + 1) ?_ c₀.succ_pos,
    fun a x => (h.and x).mono fun n y => y.1.2 _ y.2⟩
  nlinarith [a.1, Nat.mul_le_mul_left (T n).card (Nat.lt_pow_self (n := c * (c₀ + 1)) S.two).le]

end height_chain_conjectures.approximation_germ_main.U
