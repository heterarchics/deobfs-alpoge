import Proofs.witt_vector_pigeonhole
import Proofs.finsupp_weight_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def non_special_embedding : Fin n ⊕ Fin (n - 1) → tree_node_tree_pullback_submodule (const_dep_two n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def special_element (hn : 1 ≤ n) : tree_node_tree_pullback_submodule (const_dep_two n) := ⟨(1, 0), hn⟩

theorem non_special_embedding_injective : Function.Injective (non_special_embedding (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : tree_node_tree_pullback_submodule (const_dep_two n) => v.1.2) h))
  · exact absurd (congrArg (fun v : tree_node_tree_pullback_submodule (const_dep_two n) => v.1.1) h) (by simp [non_special_embedding])
  · exact absurd (congrArg (fun v : tree_node_tree_pullback_submodule (const_dep_two n) => v.1.1) h) (by simp [non_special_embedding])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : tree_node_tree_pullback_submodule (const_dep_two n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem non_special_ne_special (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : non_special_embedding s ≠ special_element hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : tree_node_tree_pullback_submodule (const_dep_two n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : tree_node_tree_pullback_submodule (const_dep_two n) => v.1.2) h
    omega

theorem nonminimal_element_represented (hn : 1 ≤ n) (v : tree_node_tree_pullback_submodule (const_dep_two n)) (boolean_component_weight : v ≠ special_element hn) : ∃ s,
    non_special_embedding s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl boolean_component_weight
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sum_split_zero_and_succ (hn : 1 ≤ n) (f : tree_node_tree_pullback_submodule (const_dep_two n) → ℝ) :
    ∑ v, f v = f (special_element hn) + ∑ s, f (non_special_embedding s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (special_element hn))]
  congr 1
  have h : Finset.univ.erase (special_element hn) = Finset.univ.image non_special_embedding := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨nonminimal_element_represented hn v, by rintro ⟨s, rfl⟩; exact non_special_ne_special hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => non_special_embedding_injective hab]

theorem weight_eq_sum_2 {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem expansion_diophantine_approximation_bounds_3 (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : grid_index_type (const_dep_two n)) :
    field_extension_degree p ω a = a (special_element hn) * (ω 1 * monomial_weight p (special_element hn)) +
      ∑ s, (a (non_special_embedding s) : ℝ) * (ω (non_special_embedding s).1.1 * monomial_weight p (non_special_embedding s)) := by
  unfold field_extension_degree
  rw [weight_eq_sum_2, sum_split_zero_and_succ hn]
  rfl

theorem one_eq_zero_diophantine_approximation_bounds_3 : fin_two_indicator 1 = 0 := by simp [fin_two_indicator]

omit [Fact p.Prime] in
theorem special_value_diophantine_approximation_bounds_3 (hn : 1 ≤ n) : monomial_weight p (special_element hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def weight_factor_diophantine_approximation_bounds_3 (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * fin_two_indicator (non_special_embedding s).1.1) * monomial_weight p (non_special_embedding s)

theorem weight_function_positive_liouville_witt_cardinality {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam)
    (s : Fin n ⊕ Fin (n - 1)) : 0 < weight_factor_diophantine_approximation_bounds_3 p n lam s := by
  have hx : 0 ≤ fin_two_indicator (non_special_embedding s).1.1 := by unfold fin_two_indicator; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (weight_positive_graded_ideal_witt_constructions (p := p) _)

def restrict_to_non_special (a : grid_index_type (const_dep_two n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (non_special_embedding s)

theorem restrict_to_non_special_apply (a : grid_index_type (const_dep_two n)) (s : Fin n ⊕ Fin (n - 1)) :
    restrict_to_non_special a s = a (non_special_embedding s) := rfl

omit [Fact p.Prime] in
theorem finsupp_weight_formula_liouville_witt_cardinality (hn : 1 ≤ n) (lam : ℝ) (a : grid_index_type (const_dep_two n)) :
    Finsupp.weight (weight_factor_diophantine_approximation_bounds_3 p n lam) (restrict_to_non_special a) =
      field_extension_degree p 1 a - a (special_element hn) * monomial_weight p (special_element hn) + lam * field_extension_degree p fin_two_indicator a := by
  rw [weight_eq_sum_2, expansion_diophantine_approximation_bounds_3 hn 1 a, expansion_diophantine_approximation_bounds_3 hn fin_two_indicator a]
  simp only
      [restrict_to_non_special_apply, weight_factor_diophantine_approximation_bounds_3, Pi.one_apply, one_mul, one_eq_zero_diophantine_approximation_bounds_3, zero_mul, mul_zero,
      zero_add]
  have h : ∀ s, (a (non_special_embedding s) : ℝ) *
      ((1 + lam * fin_two_indicator (non_special_embedding s).1.1) * monomial_weight p (non_special_embedding s)) =
      a (non_special_embedding s) * monomial_weight p (non_special_embedding s) +
        lam * (a (non_special_embedding s) * (fin_two_indicator (non_special_embedding s).1.1 * monomial_weight p (non_special_embedding s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem prod_weight_eq_pow_mul_prod (lam : ℝ) :
    ∏ s, weight_factor_diophantine_approximation_bounds_3 p n lam s = (1 + lam) ^ n * ∏ s, monomial_weight p (non_special_embedding (n := n) s) := by
  simp only [weight_factor_diophantine_approximation_bounds_3, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [non_special_embedding, fin_two_indicator]

theorem card_fin_sum_fin (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_p_pow_j_plus_one_le_two_p_pow_m {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem weight_sum_upper_bound_liouville_witt_cardinality (hn : 1 ≤ n) {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam) :
    ∑ s, weight_factor_diophantine_approximation_bounds_3 p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact sum_p_pow_j_plus_one_le_two_p_pow_m hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range
        (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [sum_p_pow_j_plus_one_le_two_p_pow_m hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, weight_factor_diophantine_approximation_bounds_3 p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) /
      (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [weight_factor_diophantine_approximation_bounds_3, non_special_embedding, fin_two_indicator, monomial_weight]
  have eB : ∑ j : Fin (n - 1), weight_factor_diophantine_approximation_bounds_3 p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^
      (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [weight_factor_diophantine_approximation_bounds_3, non_special_embedding, fin_two_indicator, monomial_weight]
  rw [eA, eB]
  nlinarith


theorem injectivity_of_norm_on_finsupp (hn : 1 ≤ n) {a b : grid_index_type (const_dep_two n)} {γ : ℝ} (ha : field_extension_degree p 1 a = γ)
    (hb : field_extension_degree p 1 b = γ) (h : restrict_to_non_special a = restrict_to_non_special b) : a = b := by
  have hs : ∀ s, a (non_special_embedding s) = b (non_special_embedding s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases boolean_component_weight : v = special_element hn
  · subst boolean_component_weight
    have e1 := expansion_diophantine_approximation_bounds_3 (p := p) hn 1 a
    have e2 := expansion_diophantine_approximation_bounds_3 (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := weight_positive_graded_ideal_witt_constructions (p := p) (special_element hn)
    have h' : (a (special_element hn) : ℝ) * monomial_weight p (special_element hn) = b (special_element hn) * monomial_weight p (special_element hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := nonminimal_element_represented hn v boolean_component_weight
    exact hs s

theorem ncard_upper_bound_liouville_witt_cardinality (hn : 1 ≤ n) {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam) (e ν : ℕ) :
    ((valuation_level_set_liouville_witt_cardinality p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, monomial_weight p (non_special_embedding (n := n) s))) := by
  have hw := weight_function_positive_liouville_witt_cardinality (p := p) (n := n) is_homogeneous_2
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg is_homogeneous_2 (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (valuation_level_set_liouville_witt_cardinality p n e ν).ncard ≤
      {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (weight_factor_diophantine_approximation_bounds_3 p n lam) b ≤ (e : ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn restrict_to_non_special ?_ ?_ (weight_bounded_set_finite_substitution_coefficient_estimates hw _)
    · rintro a ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩
      change Finsupp.weight (weight_factor_diophantine_approximation_bounds_3 p n lam) (restrict_to_non_special a) ≤ (e : ℝ) + lam * ν
      rw [finsupp_weight_formula_liouville_witt_cardinality hn, imaginary_part_inequality]
      have h0 : 0 ≤ (a (special_element hn) : ℝ) * monomial_weight p (special_element hn) :=
        mul_nonneg (Nat.cast_nonneg _) (weight_positive_graded_ideal_witt_constructions (p := p) _).le
      have h2 : lam * field_extension_degree p fin_two_indicator a ≤ lam * ν := mul_le_mul_of_nonneg_left main_implication_one_holds_number_theoretic_transfer.le is_homogeneous_2
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact injectivity_of_norm_on_finsupp hn ha hb hab
  have h2 := count_scaled hw hT
  rw [card_fin_sum_fin hn, prod_weight_eq_pow_mul_prod] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, weight_factor_diophantine_approximation_bounds_3 p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have l_ne_one : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, monomial_weight p (non_special_embedding (n := n) s) := Finset.prod_pos fun s _ => weight_positive_graded_ideal_witt_constructions (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [weight_sum_upper_bound_liouville_witt_cardinality (p := p) hn is_homogeneous_2]) _

def construct_finsupp_from_data (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : grid_index_type (const_dep_two n) :=
  Finsupp.single (special_element hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (non_special_embedding s).1.2)
      + Finsupp.mapDomain non_special_embedding b

omit [Fact p.Prime] in
theorem mk_finsupp_recover_tail (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : construct_finsupp_from_data p hn e b (non_special_embedding s) = b s := by
  rw [construct_finsupp_from_data, Finsupp.add_apply, Finsupp.single_eq_of_ne (non_special_ne_special hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective non_special_embedding_injective b s

omit [Fact p.Prime] in
theorem finsupp_at_distinguished_index (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    construct_finsupp_from_data p hn e b (special_element hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (non_special_embedding s).1.2 := by
  rw [construct_finsupp_from_data, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact non_special_ne_special hn s hs),
        add_zero]

theorem finsupp_weight_recovers_e (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => monomial_weight p (non_special_embedding s)) b < e) : field_extension_degree p 1
        (construct_finsupp_from_data p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * monomial_weight p (non_special_embedding s) =
      p * ((∑ s, b s * p ^ (non_special_embedding s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((non_special_embedding s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [weight_eq_sum_2, key] at hb
  have hM : ∑ s, b s * p ^ (non_special_embedding s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (non_special_embedding s).1.2 : ℕ) : ℝ) < p *
        ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [expansion_diophantine_approximation_bounds_3 hn 1, finsupp_at_distinguished_index]
  simp only [mk_finsupp_recover_tail, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, special_value_diophantine_approximation_bounds_3, hpn]
  push_cast
  field_simp
  ring

theorem ncard_lower_bound (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, monomial_weight p (non_special_embedding (n := n) s)) ≤
      (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard := by
  have hw : ∀ s, 0 < monomial_weight p (non_special_embedding (n := n) s) := fun s => weight_positive_graded_ideal_witt_constructions (p := p) _
  have h1 := finsupp_weight_lower_bound_graded_ideal_witt_constructions hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [card_fin_sum_fin hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (construct_finsupp_from_data p hn e) (fun b hb => finsupp_weight_recovers_e hn e b hb) ?_
    ((sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) (dep := const_dep_two n) (e : ℝ)).subset fun a (ha : field_extension_degree p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← mk_finsupp_recover_tail (p := p) hn e b s, h, mk_finsupp_recover_tail]

theorem cardinality_strict_inequality (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (is_homogeneous_2 : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^
        (2 * n)) :
    d * (valuation_level_set_liouville_witt_cardinality p n e ν).ncard < (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard := by
  have bound_monotone_exponent := ncard_upper_bound_liouville_witt_cardinality (p := p) hn is_homogeneous_2 e ν
  have ideal_restriction_norm_bound := ncard_lower_bound (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h bound_monotone_exponent
  have coroot_commutes_with_other_e : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg is_homogeneous_2 (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := coroot_commutes_with_other_e.trans_le heE
  have l_ne_one : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos l_ne_one n).le (pow_nonneg coroot_commutes_with_other_e.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, monomial_weight p (non_special_embedding (n := n) s) := Finset.prod_pos fun s _ => weight_positive_graded_ideal_witt_constructions (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, monomial_weight p (non_special_embedding (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, monomial_weight p (non_special_embedding (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (valuation_level_set_liouville_witt_cardinality p n e ν).ncard : ℕ) : ℝ) < (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left bound_monotone_exponent (Nat.cast_nonneg d)).trans_lt (hmid.trans_le ideal_restriction_norm_bound)
  exact_mod_cast hfin

end Count

theorem witt_vector_existence_via_lambda_bound : sufficient_condition_via_lambda_bound := by
  intro n d e ν lam hn he is_homogeneous_2 h
  exact uniform_pigeonhole_witt_vector n d e ν fun p _ => cardinality_strict_inequality (p := p) hn he is_homogeneous_2 h

end multivariate_polynomial_homogeneous.liouville_witt_cardinality

end
