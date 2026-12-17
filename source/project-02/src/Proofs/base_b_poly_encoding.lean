module
public import Proofs.linear_form_iteration
public import Proofs.root_poly_approximation
public import Proofs.valuation_rename_mul_bound
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
namespace polynomial_encoding_degree
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem base_b_digit_representation_unique_polynomial_encoding_degree {b : ℕ} : ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i < b) → (∀ i, g i < b) →
    ∑ i, f i * b ^ (i : ℕ) = ∑ i, g i * b ^ (i : ℕ) → f = g
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | n + 1, f, g, hf, hg, h => by
    have e : ∀ u : Fin (n + 1) → ℕ, ∑ i, u i * b ^ (i : ℕ) = u 0 + b * ∑ i : Fin n, u i.succ * b ^ (i : ℕ) := by
      intro u
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    rw [e f, e g] at h
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hf 0)
    have h0 : f 0 = g 0 := by
      have := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using this
    have h1 := base_b_digit_representation_unique_polynomial_encoding_degree (f := fun i => f i.succ) (g := fun i => g i.succ) (fun _ => hf _) (fun _ => hg _) (by
      have := congrArg (· / b) h
      simpa [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), Nat.div_eq_of_lt (hg 0)] using this)
    funext i
    exact Fin.cases h0 (fun j => congrFun h1 j) i

theorem base_b_sum_bounded {b : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < b) → ∑ i, f i * b ^ (i : ℕ) < b ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun (i : Fin n) _ =>
      show f i.succ * b ^ ((i.succ : Fin (n + 1)) : ℕ) = b * (f i.succ * b ^ (i : ℕ)) by
        rw [Fin.val_succ, pow_succ]; ring, ← Finset.mul_sum]
    have h := base_b_sum_bounded (f := fun i => f i.succ) fun _ => hf _
    have h0 := hf 0
    have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [pow_succ, mul_comm (b ^ n)]
    simp only [Fin.val_zero, pow_zero, mul_one]
    nlinarith

variable {E σ : Type} [Field E] [Fintype σ] {s : ℕ}

def encode_mvarpoly_index (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) : ℕ := ∑ j, α j * b ^ (e j : ℕ) + k * b ^ s

def kron_id (b : ℕ) (e : σ ≃ Fin s) : Polynomial (MvPolynomial σ E) →+* Polynomial E :=
  Polynomial.eval₂RingHom (eval₂Hom Polynomial.C fun j => Polynomial.X ^ b ^ (e j : ℕ)) (Polynomial.X ^ b ^ s)

theorem encode_mvarpoly_index_as_fin_sum (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) :
    encode_mvarpoly_index b e α k = ∑ i : Fin (s + 1), Fin.lastCases k (fun i => α (e.symm i)) i * b ^ (i : ℕ) := by
  rw [Fin.sum_univ_castSucc, encode_mvarpoly_index, Fin.lastCases_last, Fin.val_last]
  simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
  congr 1
  rw [← e.sum_comp]
  simp

theorem encode_injective_bounded {b : ℕ} (e : σ ≃ Fin s) {α β : σ →₀ ℕ} {k l : ℕ} (hα : ∀ j, α j < b) (hβ : ∀ j, β j < b)
    (hk : k < b) (hl : l < b) (h : encode_mvarpoly_index b e α k = encode_mvarpoly_index b e β l) : α = β ∧ k = l := by
  rw [encode_mvarpoly_index_as_fin_sum, encode_mvarpoly_index_as_fin_sum] at h
  have hd := base_b_digit_representation_unique_polynomial_encoding_degree (b := b) (f := fun i : Fin (s + 1) => Fin.lastCases k (fun i => α (e.symm i)) i)
    (g := fun i : Fin (s + 1) => Fin.lastCases l (fun i => β (e.symm i)) i)
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hk, hα])
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hl, hβ]) h
  refine ⟨Finsupp.ext fun j => ?_, by simpa using congrFun hd (Fin.last s)⟩
  simpa using congrFun hd (e j).castSucc

theorem encode_upper_bound {b : ℕ} (e : σ ≃ Fin s) {α : σ →₀ ℕ} (k : ℕ) (hα : ∀ j, α j < b) :
    encode_mvarpoly_index b e α k < (k + 1) * b ^ s := by
  have h : ∑ j, α j * b ^ (e j : ℕ) < b ^ s := by
    rw [← e.symm.sum_comp]
    simpa using base_b_sum_bounded (f := fun i => α (e.symm i)) fun i => hα _
  rw [encode_mvarpoly_index, add_mul, one_mul]
  omega

theorem ring_hom_expanded_as_sum (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) :
    kron_id b e F = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      Polynomial.C ((F.coeff k).coeff α) * Polynomial.X ^ encode_mvarpoly_index b e α k := by
  rw [kron_id, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_eval₂Hom, eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_assoc, encode_mvarpoly_index, pow_add]
  congr 1
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact mul_comm _ _

theorem ring_hom_coeff_formula (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) (n : ℕ) :
    (kron_id b e F).coeff n = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      if n = encode_mvarpoly_index b e α k then (F.coeff k).coeff α else 0 := by
  simp only [ring_hom_expanded_as_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

def is_b_reduced (b : ℕ) (F : Polynomial (MvPolynomial σ E)) : Prop :=
  F.natDegree < b ∧ ∀ k, ∀ α ∈ (F.coeff k).support, ∀ j, α j < b

theorem ring_hom_coeff_nonzero_match {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : is_b_reduced b F)
    {k : ℕ} {α : σ →₀ ℕ} (h : (F.coeff k).coeff α ≠ 0) :
    (kron_id b e F).coeff (encode_mvarpoly_index b e α k) = (F.coeff k).coeff α := by
  classical
  have hk : k ∈ F.support := Polynomial.mem_support_iff.2 fun h' => h (by simp [h'])
  have hα : α ∈ (F.coeff k).support := mem_support_iff.2 h
  have hlt : ∀ k' ∈ F.support, k' < b := fun k' hk' => (Polynomial.le_natDegree_of_mem_supp k' hk').trans_lt hF.1
  rw [ring_hom_coeff_formula, Finset.sum_eq_single_of_mem k hk, Finset.sum_eq_single_of_mem α hα, ite_eq_left rfl]
  · intro β hβ kernel_nonzero
    exact ite_eq_right fun h' => kernel_nonzero (encode_injective_bounded e (hF.2 k α hα) (hF.2 k β hβ) (hlt k hk) (hlt k hk) h').1.symm
  · intro k' hk' kernel_nonzero
    refine Finset.sum_eq_zero fun β hβ => ite_eq_right fun h' => kernel_nonzero ?_
    exact (encode_injective_bounded e (hF.2 k α hα) (hF.2 k' β hβ) (hlt k hk) (hlt k' hk') h').2.symm

omit [Fintype σ] in
theorem ring_hom_coeff_zero_or_original {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : is_b_reduced b F)
    (n : ℕ) :
    (kron_id b e F).coeff n = 0 ∨ ∃ k α, (kron_id b e F).coeff n = (F.coeff k).coeff α := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  by_cases h : ∃ k ∈ F.support, ∃ α ∈ (F.coeff k).support, n = encode_mvarpoly_index b e α k
  · obtain ⟨k, -, α, hα, rfl⟩ := h
    exact Or.inr ⟨k, α, ring_hom_coeff_nonzero_match e hF (mem_support_iff.1 hα)⟩
  · push Not at h
    refine Or.inl ?_
    rw [ring_hom_coeff_formula]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα => ite_eq_right (h k hk α hα)

omit [Fintype σ] in
theorem monic_map_monic_degree {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : F.Monic)
    (hb : is_b_reduced b F) : (kron_id b e F).Monic ∧ (kron_id b e F).natDegree = F.natDegree * b ^ s := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  have h0 : encode_mvarpoly_index b e 0 F.natDegree = F.natDegree * b ^ s := by simp [encode_mvarpoly_index]
  have h1 : (F.coeff F.natDegree).coeff 0 ≠ 0 := by simp [hF.coeff_natDegree]
  have htop : (kron_id b e F).coeff (F.natDegree * b ^ s) = 1 := by
    rw [← h0, ring_hom_coeff_nonzero_match e hb h1, hF.coeff_natDegree, AddMonoidAlgebra.coeff_one_zero]
  have hle : ∀ k ∈ F.support, ∀ α ∈ (F.coeff k).support, encode_mvarpoly_index b e α k ≤ F.natDegree * b ^ s := by
    intro k hk α hα
    rcases (Polynomial.le_natDegree_of_mem_supp k hk).lt_or_eq with factorial_divisibility_preservation | rfl
    · exact (encode_upper_bound e k (hb.2 k α hα)).le.trans (Nat.mul_le_mul_right _ factorial_divisibility_preservation)
    · rw [hF.coeff_natDegree, ← C_1, support_C, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
      rw [hα, h0]
  have total_coeff_degree : (kron_id b e F).natDegree = F.natDegree * b ^ s := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [htop]; exact one_ne_zero)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [ring_hom_coeff_formula]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα =>
      ite_eq_right (by have := hle k hk α hα; omega)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, total_coeff_degree, htop], total_coeff_degree⟩

omit [Fintype σ] in
theorem totalDegree_equiv_bound {F : Polynomial (MvPolynomial σ E)} {D : ℕ}
    (h : ∀ k ∈ F.support, k + (F.coeff k).totalDegree ≤ D) :
    ((optionEquivLeft E σ).symm F).totalDegree ≤ D := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [map_mul, map_pow]
  refine (totalDegree_mul _ _).trans ?_
  have e1 : (optionEquivLeft E σ).symm (Polynomial.C (F.coeff k)) = rename some (F.coeff k) := by
    simp [optionEquivLeft]
  rw [e1, optionEquivLeft_symm_X, totalDegree_X_pow]
  have := totalDegree_rename_le some (F.coeff k)
  have := h k hk
  omega

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding h hb, hH⟩

theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : bounded_dependence_with_constant g y 0 :=
  ⟨X none, X_ne_zero _, step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding hg (step_base_weak_bound.degree_of_variable _), by simp⟩

theorem height_esymm (N j : ℕ) : bounded_height_number_field_structure (N + 2 ^ N) (esymm (Fin N) ℤ j) := by
  have h := step_base_auxiliary_bound.height_finset_sum_number_field_approximation_and_witt_vectors (g := N) (Finset.powersetCard j (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t _ =>
      step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (by simpa using t.card_le_univ)
        (step_base_weak_bound.height_finset_prod_number_field_approximation_and_witt_vectors t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ => step_base_weak_bound.degree_of_variable i)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  exact step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (by have := Nat.choose_le_two_pow N j; omega) h

theorem monic_factor_coefficient_bound {G : ℕ → ℕ} (hG : has_nat_size.entropy_admissibility G) (hG' : good_function_structure_probabilistic_independence_bounds G) (B : alg_indep_data_algebraic_independence_bounding) {E σ : Type} [Field E] [IsAlgClosed E]
    [Algebra E B.K] [Fintype σ] {m : ℕ} {P Q : Polynomial (MvPolynomial σ E)} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : P ∣ Q) (hτ : Fintype.card B.τ ≤ m) (hσ : Fintype.card σ ≤ m) (hq_exists : Q.natDegree ≤ m)
    (one_minus_eps_commutes_with_ad : ∀ k, (Q.coeff k).totalDegree ≤ m)
    (hQs : ∀ k α, bounded_dependence_with_constant m B.y (algebraMap E B.K ((Q.coeff k).coeff α))) :
    P.natDegree ≤ m ∧ (∀ k, (P.coeff k).totalDegree ≤ 2 * m) ∧
      ∀ k α, bounded_dependence_with_constant (aux_t_expression G m) B.y (algebraMap E B.K ((P.coeff k).coeff α)) := by
  classical
  have h_log_height_nonneg_2 : Q ≠ 0 := hQ.ne_zero
  have h_divides : P.natDegree ≤ m := (Polynomial.natDegree_le_of_dvd hPQ h_log_height_nonneg_2).trans hq_exists
  have hPc : ∀ k, (P.coeff k).totalDegree ≤ 2 * m := by
    have h_matrix_eq_3 : ((optionEquivLeft E σ).symm Q).totalDegree ≤ 2 * m :=
      totalDegree_equiv_bound fun k hk => by
        have := Polynomial.le_natDegree_of_mem_supp k hk
        have := one_minus_eps_commutes_with_ad k
        omega
    have hle := totalDegree_le_of_dvd_of_isDomain (map_dvd (optionEquivLeft E σ).symm hPQ)
      ((map_ne_zero_iff _ (optionEquivLeft E σ).symm.injective).2 h_log_height_nonneg_2)
    intro k
    have := totalDegree_coeff_optionEquivLeft_le E σ ((optionEquivLeft E σ).symm P) k
    rw [AlgEquiv.apply_symm_apply] at this
    omega
  refine ⟨h_divides, hPc, fun k α => ?_⟩
  set m' := (2 * m + 1) ^ (m + 1) with hm'
  have h_one_le : 2 * m + 1 ≤ m' := Nat.le_self_pow (by omega) _
  have h_poly_eval : is_b_reduced (2 * m + 1) P := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := hPc k; omega)⟩
  have h_b_ne_zero_2 : is_b_reduced (2 * m + 1) Q := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := one_minus_eps_commutes_with_ad k; omega)⟩
  set e := Fintype.equivFin σ
  obtain ⟨p_eq_maximal_ideal, h_find_spec⟩ := monic_map_monic_degree e hP h_poly_eval
  obtain ⟨h_witness_exists_3, h_intro_59⟩ := monic_map_monic_degree e hQ h_b_ne_zero_2
  have house_pow_le_pow_house : ∀ d ≤ m, d * (2 * m + 1) ^ Fintype.card σ ≤ m' := fun d hd =>
    (Nat.mul_le_mul (hd.trans (by omega : m ≤ 2 * m + 1)) (Nat.pow_le_pow_right (by omega) hσ)).trans
      (le_of_eq (pow_succ' _ _).symm)
  have hPN : (kron_id (2 * m + 1) e P).natDegree ≤ m' := h_find_spec ▸ house_pow_le_pow_house _ h_divides
  have h_sign_map : (kron_id (2 * m + 1) e Q).natDegree ≤ m' := h_intro_59 ▸ house_pow_le_pow_house _ hq_exists
  have hfb : 1 ≤ aux_t_expression G m := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hG'.lower_tail_sup _))
  by_cases h0 : (P.coeff k).coeff α = 0
  · rw [h0, map_zero]
    exact divisibility_at_zero_divisibility_degree_wronskian_bound _ hfb
  have bounded_integral_power_and_root : ∀ ρ ∈ (kron_id (2 * m + 1) e P).roots,
      bounded_dependence_with_constant (G (2 * m' + 2)) B.y (algebraMap E B.K ρ) := by
    intro ρ hρ
    refine cone_pred_power_degree_bound hG.2.2.2.2.2.2.2.2.1 B (R := (kron_id (2 * m + 1) e Q).map (algebraMap E B.K))
      (h_witness_exists_3.map _).ne_zero (Polynomial.natDegree_map_le.trans h_sign_map) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]
      rcases ring_hom_coeff_zero_or_original e h_b_ne_zero_2 i with h | ⟨k', α', h⟩
      · rw [h, map_zero]
        exact divisibility_at_zero_divisibility_degree_wronskian_bound _ (by omega)
      · rw [h]
        exact evaluation_divisibility_monotone (by omega) (hQs k' α')
    · have := ((Polynomial.mem_roots'.1 hρ).2.dvd (map_dvd (kron_id (2 * m + 1) e) hPQ)).eq_zero
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, this, map_zero]
  have hn : encode_mvarpoly_index (2 * m + 1) e α k ≤ (kron_id (2 * m + 1) e P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [ring_hom_coeff_nonzero_match e h_poly_eval h0]; exact h0)
  rw [← ring_hom_coeff_nonzero_match e h_poly_eval h0,
    Polynomial.coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree hn, p_eq_maximal_ideal.leadingCoeff, one_mul]
  set j := (kron_id (2 * m + 1) e P).natDegree - encode_mvarpoly_index (2 * m + 1) e α k
  set l := (kron_id (2 * m + 1) e P).roots.toList with hl
  have hlen : l.length ≤ m' := by rw [hl, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]; exact hPN
  let f : Fin l.length → B.K := fun i => algebraMap E B.K (l.get i)
  have hf : ∀ i, bounded_dependence_with_constant (G (2 * m' + 2) + m') B.y (f i) := fun i =>
    evaluation_divisibility_monotone (by omega) (bounded_integral_power_and_root _ (Multiset.mem_toList.1 (List.get_mem l i)))
  have hx : aeval f (C ((-1) ^ j) * esymm (Fin l.length) ℤ j) =
      algebraMap E B.K ((-1) ^ j * (kron_id (2 * m + 1) e P).roots.esymm j) := by
    have hfl : f = algebraMap E B.K ∘ l.get := rfl
    simp only [map_mul, map_pow, map_neg, map_one]
    congr 1
    rw [hfl, MvPolynomial.aeval_algebraMap_apply, aeval_esymm_eq_multiset_esymm, Fin.univ_val_map,
      List.ofFn_get, hl, Multiset.coe_toList]
  have h2 : 2 ^ l.length ≤ G (2 * m' + 2) :=
    ((Nat.pow_le_pow_right (by norm_num) (by omega : l.length ≤ 2 * m' + 2 + 2)).trans
      (Nat.pow_le_pow_left (by omega) _)).trans (hG'.2 _)
  refine (hG.2.1 B _ (Fin l.length)).1 f _ hf ⟨C ((-1) ^ j) * esymm (Fin l.length) ℤ j, 1, ?_, ?_, by simp, ?_⟩
  · have hr : G (2 * m' + 2) = G (2 * (2 * m + 1) ^ (m + 1) + 2) := rfl
    exact step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (by omega)
      (step_base_auxiliary_bound.valuation_mul_ball_containment_transcendence (step_base_weak_bound.height_constant_number_field_approximation_and_witt_vectors (g := 0) _ (by simp)) (height_esymm l.length j))
  · simpa using step_base_weak_bound.height_constant_number_field_approximation_and_witt_vectors (σ := Fin l.length) (g := G (2 * m' + 2) + m') 1
      (by simpa using Nat.one_le_two_pow)
  · rw [map_one, one_mul, hx]

end polynomial_encoding_degree
end valuation_height_bounds_3.derivation_height_main
