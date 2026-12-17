import Proofs.witt_vector_truncation_valuation
import Proofs.witt_vector_valuation_3

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V

section section_name_21
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

omit hp in
private theorem witt_vector_init_coeff_number_field_approximation_and_witt_vectors (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

private def witt_vector_shift_number_field_approximation_and_witt_vectors (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)

private theorem witt_vector_decomposition_number_field_approximation_and_witt_vectors (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (witt_vector_shift_number_field_approximation_and_witt_vectors n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, witt_vector_shift_number_field_approximation_and_witt_vectors, WittVector.coeff_mk]
  · intro k
    rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem witt_coeff_add_eq_init_succ (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [witt_vector_init_coeff_number_field_approximation_and_witt_vectors, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

private theorem witt_vector_add_coeff_beyond_support (x y : WittVector p R) (l : ℕ) (hy : ∀ i ≤ l, y.coeff i = 0) :
    (x + y).coeff l = x.coeff l := by
  rw [witt_coeff_add_eq_init_succ]
  have h0 : WittVector.init (l + 1) y = 0 := by
    ext i
    rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors, WittVector.zero_coeff]
    split_ifs with h
    · exact hy i (by omega)
    · rfl
  rw [h0, add_zero]
  simp only [witt_vector_init_coeff_number_field_approximation_and_witt_vectors, Nat.lt_succ_self, ↓reduceIte]

variable [CharP R p]

private theorem witt_coeff_teichmuller_mul (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := witt_vector_decomposition_number_field_approximation_and_witt_vectors g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * witt_vector_shift_number_field_approximation_and_witt_vectors 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (witt_vector_shift_number_field_approximation_and_witt_vectors 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, witt_vector_shift_number_field_approximation_and_witt_vectors,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

private theorem witt_vector_verschiebung_factorization (D : WittVector p R) (hD : D.coeff 0 = 0)
    (k : ℕ) (y : WittVector p R) : ∃ z, y * D ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨e, he⟩ : ∃ e, D = WittVector.verschiebung^[1] e :=
    ⟨D.shift 1, WittVector.eq_iterate_verschiebung fun i hi => by
      rw [Nat.lt_one_iff.1 hi]; exact hD⟩
  induction k with
  | zero => exact ⟨y, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] e, ?_⟩
    rw [pow_succ, ← mul_assoc, hz, he, WittVector.iterate_verschiebung_mul]

end section_name_21

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type}
  [CommRing S] [Algebra K S] (x : η → WittVector p S)

omit [CharP K p] in
private theorem predicate_holds_at_zero_witt_vector_predicate_closure (c : ℝ) : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem witt_vector_approximation_pow {c : ℕ} {y : WittVector p S} (hy : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K n x c y) (k : ℕ) :
    auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K n x (k * c : ℕ) (y ^ k) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property p K n η S x
  induction k with
  | zero =>
    have h := hint 1
    simp only [Int.cast_one] at h
    simpa using h
  | succ k ih =>
    have h := hmul _ _ _ _ ih hy
    rw [pow_succ]
    convert h using 2
    ring_nf

private theorem teichmuller_coeff_zero_bound (l : η) (hn : 0 < n) :
    auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K n x (1 : ℕ) (WittVector.teichmuller p ((x l).coeff 0)) := by
  obtain ⟨-, -, -, hgen, -⟩ := auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property p K n η S x
  intro i hi
  rcases i with _ | i
  · rw [WittVector.teichmuller_coeff_zero]
    simpa using hgen l 0 hn
  · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    exact Submodule.zero_mem _

end Span

theorem is_witt_vector_valuation_filtration_3_2 : witt_vector_coefficient_membership_witt_vector_valuation_filtration_3 := by
  intro p _ m σ K S η _ _ _ _ w o o' a boolean_component_weight hab j hj
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨-, -, -, hgen, -, bound_add_diophantine_approximation_bounds_7, hmul, -⟩ := auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property p K (m + 1) η S w
  have hu : ((w o).coeff 0)⁻¹ * (w o).coeff 0 = 1 := inv_mul_cancel₀ boolean_component_weight
  set v0 := (w o).coeff 0 with cons_le_sum_pairs
  set t := WittVector.teichmuller p (v0 ^ σ) with ht
  set τ := WittVector.teichmuller p (v0⁻¹ ^ σ) with hτ
  have h_norm_le_tau : τ * t = 1 := by rw [ht, hτ, ← map_mul, ← mul_pow, hu, one_pow, map_one]
  set D := t - w o ^ σ with hD
  have hD0 : D.coeff 0 = 0 := by
    rw [hD, ← WittVector.constantCoeff_apply, map_sub, map_pow, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, ht, WittVector.teichmuller_coeff_zero, sub_self]
  have hrec : a = τ * w o' + a * (τ * D) := by
    have h1 : a * t = w o' + a * D := by rw [← hab, hD]; ring_nf
    calc a = a * (τ * t) := by rw [h_norm_le_tau, mul_one]
      _ = τ * (a * t) := by ring_nf
      _ = τ * w o' + a * (τ * D) := by rw [h1]; ring_nf
  have hsum : ∀ r, a = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k + a * (τ * D) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      calc a = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k + a * (τ * D) ^ r := ih
        _ = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k +
            (τ * w o' + a * (τ * D)) * (τ * D) ^ r := by rw [← hrec]
        _ = _ := by ring_nf
  have log_height_bound : ∀ k ∈ Finset.range (j + 1),
      t ^ (j + 1) * (τ ^ (k + 1) * w o' * D ^ k) = t ^ (j - k) * w o' * D ^ k := by
    intro k hk
    have hk' : j + 1 = (j - k) + (k + 1) := by have := Finset.mem_range.1 hk; omega
    rw [hk', pow_add]
    calc t ^ (j - k) * t ^ (k + 1) * (τ ^ (k + 1) * w o' * D ^ k)
        = t ^ (j - k) * (τ * t) ^ (k + 1) * w o' * D ^ k := by ring_nf
      _ = _ := by rw [h_norm_le_tau, one_pow, mul_one]
  have hsplit : t ^ (j + 1) * a = ∑ k ∈ Finset.range (j + 1), t ^ (j - k) * w o' * D ^ k +
      t ^ (j + 1) * a * τ ^ (j + 1) * D ^ (j + 1) := by
    conv_lhs => rw [hsum (j + 1)]
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl log_height_bound]
    ring_nf
  have hlhs : (t ^ (j + 1) * a).coeff j = v0 ^ (σ * (j + 1) * p ^ j) * a.coeff j := by
    rw [ht, ← map_pow, witt_coeff_teichmuller_mul, ← pow_mul, ← pow_mul, mul_assoc]
  obtain ⟨z, hz⟩ := witt_vector_verschiebung_factorization D hD0 (j + 1) (t ^ (j + 1) * a * τ ^ (j + 1))
  have ideal_restriction_norm_bound : ∀ i ≤ j, (t ^ (j + 1) * a * τ ^ (j + 1) * D ^ (j + 1)).coeff i = 0 := by
    intro i hi
    rw [hz]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)
  rw [← hlhs, hsplit, witt_vector_add_coeff_beyond_support _ _ _ ideal_restriction_norm_bound]
  have hn : 0 < m + 1 := Nat.succ_pos m
  have h_mem_set : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((1 : ℕ) : ℝ) (w o) := by simpa using hgen o
  have h_lin_indep_3 : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((1 : ℕ) : ℝ) (w o') := by simpa using hgen o'
  have htS : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((σ * 1 : ℕ) : ℝ) t := by
    rw [ht, map_pow]
    exact witt_vector_approximation_pow w (teichmuller_coeff_zero_bound w o hn) σ
  have h_last_hyp_2 : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((σ * 1 : ℕ) : ℝ) D := by
    have h2 := witt_vector_approximation_pow w h_mem_set σ
    rw [hD, sub_eq_add_neg]
    exact (bound_add_diophantine_approximation_bounds_7 _ _ _ htS (bound_add_diophantine_approximation_bounds_7 _ _ _ h2 h2).2).1
  have hS : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((1 + σ * j : ℕ) : ℝ)
      (∑ k ∈ Finset.range (j + 1), t ^ (j - k) * w o' * D ^ k) := by
    refine Finset.sum_induction _ (fun y => auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((1 + σ * j : ℕ) : ℝ) y)
      (fun y z hy hz => (bound_add_diophantine_approximation_bounds_7 _ _ _ hy hz).1) (predicate_holds_at_zero_witt_vector_predicate_closure w _) fun k hk => ?_
    have h := hmul _ _ _ _ (hmul _ _ _ _ (witt_vector_approximation_pow w htS (j - k)) h_lin_indep_3) (witt_vector_approximation_pow w h_last_hyp_2 k)
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have e : (j - k) * (σ * 1) + 1 + k * (σ * 1) = 1 + σ * j := by
      rw [mul_one, add_comm _ 1, add_assoc, ← add_mul, Nat.sub_add_cancel hk', mul_comm]
    rw [← e]
    exact h
  have h := hS j (by omega)
  convert h using 2
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
  ring_nf

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V

private theorem level_set_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {y : S} {d : ℝ}
    (hy : y ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x d) (k : ℕ) : y ^ k ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x (k * d) := by
  obtain ⟨-, house_one_le_one_house_function_and_theta_polynomials, hmul, -⟩ := auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property p K n η S x
  induction k with
  | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
  | succ k ih =>
    rw [pow_succ]
    convert hmul _ _ _ _ ih hy using 2
    push_cast
    ring

private theorem witt_vector_coefficient_bound_witt_vector_valuation_filtration_3 (hQ : witt_vector_coefficient_membership_witt_vector_valuation_filtration_3) (p : ℕ) [Fact p.Prime] (m N : ℕ)
    (K S : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
    (boolean_component_weight : v.coeff 0 ≠ 0) (hab : ∀ q, a q * v ^ σ q.2 = b q)
    (J : grid_index_type fun _ : Fin N × Fin N => m + 1) :
    v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J *
        ev K _ a (monomial J 1) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) J : ℕ) / p ^ m : ℝ) := by
  obtain ⟨-, house_one_le_one_house_function_and_theta_polynomials, hmul, -⟩ :=
    auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property p K (m + 1) (Option (Fin N × Fin N)) S (fun o => o.elim v b)
  have bound_add_diophantine_approximation_bounds_7 : ∀ f g : grid_index_type fun _ : Fin N × Fin N => m + 1,
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) f *
          ev K _ a (monomial f 1) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) f : ℕ) / p ^ m : ℝ) →
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) g *
          ev K _ a (monomial g 1) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) g : ℕ) / p ^ m : ℝ) →
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) (f + g) *
          ev K _ a (monomial (f + g) 1) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) (f + g) : ℕ) / p ^ m :
          ℝ) := by
    intro f g hf hg
    have hfg : monomial (f + g) (1 : K) = monomial f 1 * monomial g 1 := by
      rw [monomial_mul_monomial, mul_one]
    convert hmul _ _ _ _ hf hg using 1
    · simp only [map_add, Nat.cast_add, add_div]
    · rw [hfg, map_mul, map_add, pow_add]
      ring
  induction J using Finsupp.induction_linear with
  | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
  | add f g hf hg => exact bound_add_diophantine_approximation_bounds_7 f g hf hg
  | single q n =>
    have h1 := hQ p m (σ q.1.1.2) K S (Option (Fin N × Fin N)) (fun o => o.elim v b) none
      (some q.1.1) (a q.1.1) boolean_component_weight (hab q.1.1) q.1.2 (Nat.lt_succ_iff.mp q.2)
    have h_coeff_eq_4 : v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2)
          (Finsupp.single q 1) * ev K _ a (monomial (Finsupp.single q 1) 1) ∈
        auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b)
          ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2)
            (Finsupp.single q 1) : ℕ) / p ^ m : ℝ) := by
      simpa [Finsupp.weight_single, ev, aeval_monomial] using h1
    induction n with
    | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
    | succ n ih =>
      simp only [Finsupp.single_add]
      exact bound_add_diophantine_approximation_bounds_7 _ _ ih h_coeff_eq_4

theorem witt_vector_coefficient_implies_evaluation : implies_coefficient_to_ev := by
  intro hQ p _ m N K S _ _ _ _ a b v σ J E boolean_component_weight hab hE
  obtain ⟨hmono, -, hmul, hgen, -⟩ :=
    auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property p K (m + 1) (Option (Fin N × Fin N)) S (fun o => o.elim v b)
  have v_le_bound_expr := witt_vector_coefficient_bound_witt_vector_valuation_filtration_3 hQ p m N K S a b v σ boolean_component_weight hab J
  set W := Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 =>
    σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J
  set D := Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 =>
    (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) J
  set P := Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : v.coeff 0 ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b) (1 / p ^ m : ℝ) := by
    have e : (1 / p ^ m : ℝ) = 1 * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by
      field_simp
      ring
    rw [e]
    exact hgen none 0 (Nat.succ_pos m)
  have h_divisor : D ≤ P + W := by
    simp only [D, P, W, Finsupp.weight_apply, ← Finsupp.sum_add]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [smul_eq_mul]
    have : (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2 ≤
        p ^ q.1.2 + σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2 := by
      nlinarith [Nat.zero_le (σ q.1.1.2 * p ^ q.1.2)]
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ this
  have hsplit : v.coeff 0 ^ E = v.coeff 0 ^ (E - W) * v.coeff 0 ^ W := by
    rw [← pow_add, Nat.sub_add_cancel hE]
  rw [hsplit, mul_assoc]
  refine hmono ?_ (hmul _ _ _ _ (level_set_pow p K (m + 1) _ h0 (E - W)) v_le_bound_expr)
  have hle : ((E - W : ℕ) : ℝ) + D ≤ ((E + P : ℕ) : ℝ) := by exact_mod_cast (by omega)
  calc ((E - W : ℕ) : ℝ) * (1 / p ^ m) + (D : ℝ) / p ^ m
        = (((E - W : ℕ) : ℝ) + D) / p ^ m := by ring
    _ ≤ ((E + P : ℕ) : ℝ) / p ^ m := by gcongr

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V

private theorem finsupp_weight_mono {ι : Type} {w w' : ι → ℕ} (h : ∀ v, w v ≤ w' v) (f : ι →₀ ℕ) :
    Finsupp.weight w f ≤ Finsupp.weight w' f := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

private theorem finsupp_weight_add_mul {ι : Type} (w w' : ι → ℕ) (c : ℕ) (f : ι →₀ ℕ) :
    Finsupp.weight (fun v => w v + c * w' v) f = Finsupp.weight w f + c * Finsupp.weight w' f := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem sum_coeff_weight_identity {p m N : ℕ} (c : Fin N × Fin N → ℕ)
    (I : grid_index_type fun _ : Fin N × Fin N => m + 1) :
    ∑ q, c q * level_weight p I q = Finsupp.weight (fun v => c v.1.1 * p ^ v.1.2) I := by
  simp only [level_weight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem witt_vector_pow_zeroth_coeff {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (v : WittVector p S) (n : ℕ) : (v ^ n).coeff 0 = v.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem set_monotone_in_radius_gauss_norm_submodule {p : ℕ} {K : Type} [Field K] {n : ℕ} {η S : Type}
    [CommRing S] [Algebra K S] (x : η → WittVector p S) {c d : ℝ} (h : c ≤ d) :
    auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x c ≤ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x d := by
  unfold auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule weight_le_submodule_graded_ideal_witt_constructions_2
  refine Submodule.map_mono fun P hP => ?_
  rw [mem_restrictSupport_iff] at hP ⊢
  exact fun a ha => le_trans (hP ha) h

theorem implies_combinatorial_to_ev_witt_vector_valuation_filtration_3_3 : implies_combinatorial_to_ev_witt_vector_valuation_filtration_3_2 := by
  intro h_bound_6 hSM p _ m N j T y G s K S _ _ _ _ a b v σ I boolean_component_weight hab ideal_restriction_norm_bound hσ hI2 height_bound_bilinear hcol h_ih_result_2 h_sum_log_bound
  by_cases hbelow : ∃ q ∈ I.support, q.1.1.2 < q.1.1.1
  · obtain ⟨q, hq, hlt⟩ := hbelow
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    have hu : IsUnit (v ^ σ q.1.1.2) := (WittVector.isUnit_of_coeff_zero_ne_zero v boolean_component_weight).pow _
    have ha : a q.1.1 = 0 := by
      have h := hab q.1.1
      rw [ideal_restriction_norm_bound q.1.1 hlt] at h
      exact hu.mul_left_eq_zero.1 h
    have homogeneous_form_eval_diophantine_approximation_main_2 : ev K _ a (monomial I (1 : K)) = 0 := by
      simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_eq_zero hq ?_
      rw [ha, WittVector.zero_coeff]
      exact zero_pow (Finsupp.mem_support_iff.1 hq)
    rw [homogeneous_form_eval_diophantine_approximation_main_2, mul_zero]
    exact Submodule.zero_mem _
  push Not at hbelow
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  set e := (T - 2 * y - 1) * p ^ m with he
  have hdiag := h_bound_6 p m N j T y I hbelow hI2 height_bound_bilinear hcol h_ih_result_2
  let dg : Fin N → tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 := fun i => ⟨((i, i), 0), Nat.succ_pos m⟩
  have main_theorem_assembly_3 : Function.Injective dg := fun i i' h => by
    simpa [dg] using congrArg (fun w : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => w.1.1.1) h
  let D : grid_index_type fun _ : Fin N × Fin N => m + 1 := ∑ i : Fin N with j ≤ i.val, Finsupp.single (dg i) e
  have h_mem_ideal_3 : D ≤ I := by
    refine Finsupp.le_def.2 fun q => ?_
    simp only [D, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases h : ∃ i, j ≤ i.val ∧ dg i = q
    · obtain ⟨i, hi, rfl⟩ := h
      rw [Finset.sum_eq_single i]
      · simpa using hdiag i hi
      · intro i' _ kernel_nonzero
        exact ite_eq_right_iff.2 fun h' => absurd (main_theorem_assembly_3 h') kernel_nonzero
      · intro h'
        simp [hi] at h'
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i hi
        exact ite_eq_right_iff.2 fun h' => absurd ⟨i, (Finset.mem_filter.1 hi).2, h'⟩ h
  set J := I - D with def_j_eq
  have hIJ : I = D + J := (add_tsub_cancel_of_le h_mem_ideal_3).symm
  have hw : ∀ w : (tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1) → ℕ,
      Finsupp.weight w I = Finsupp.weight w D + Finsupp.weight w J := fun w => by
    conv_lhs => rw [hIJ]
    exact map_add _ _ _
  have h_witness_27 : ∀ w : (tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1) → ℕ,
      Finsupp.weight w D = ∑ i : Fin N with j ≤ i.val, e * w (dg i) := fun w => by
    simp only [D, map_sum, Finsupp.weight_single, smul_eq_mul]
  have h_sum_eq_10 : ∑ k, σ k * ∑ i, level_weight p I (i, k) =
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) I := by
    rw [← sum_coeff_weight_identity (fun q => σ q.2) I, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h_finsupp_weight : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) D
      = e * ∑ i : Fin N with j ≤ i.val, σ i := by
    rw [h_witness_27, Finset.mul_sum]
    simp [dg]
  have h_span_annihilated : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ v.1.2) I ≤
      N * T * p ^ m := by
    have h := sum_coeff_weight_identity (p := p) (fun _ => 1) I
    simp only [one_mul] at h
    rw [← h, Fintype.sum_prod_type]
    calc ∑ i, ∑ k, level_weight p I (i, k) ≤ ∑ _i : Fin N, T * p ^ m := Finset.sum_le_sum fun i _ => height_bound_bilinear i
      _ = N * T * p ^ m := by simp [mul_assoc]
  have f1 : Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 =>
        σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) J +
        s * Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2) J := by
    rw [← finsupp_weight_add_mul]
    refine finsupp_weight_mono (fun q => ?_) J
    have h := Nat.mul_le_mul_right (q.1.2 * p ^ q.1.2) (hσ q.1.1.2)
    calc σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2
        = σ q.1.1.2 * p ^ q.1.2 + σ q.1.1.2 * (q.1.2 * p ^ q.1.2) := by ring
      _ ≤ _ := Nat.add_le_add_left h _
  have f2 : s * Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2) J ≤
      s * p ^ m := by
    refine Nat.mul_le_mul_left _ ?_
    have := hw (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2)
    omega
  have parametric_hypotheses_imply_cardinality_bound := hw (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2)
  have pair_four_eq_and := hw (fun v : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ v.1.2)
  rw [h_sum_eq_10] at h_sum_log_bound
  set E := G * p ^ m - e * ∑ i : Fin N with j ≤ i.val, σ i with hE
  have hGE : G * p ^ m = E + e * ∑ i : Fin N with j ≤ i.val, σ i := by omega
  have scaled_lambda_bound_2 : Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 =>
      σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E := by omega
  have h_prod_bound := hSM p m N K S a b v σ J E boolean_component_weight hab scaled_lambda_bound_2
  have total_coeff_degree : ((E + Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J : ℕ)
      / p ^ m : ℝ) ≤ (G + N * T : ℕ) := by
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 hpos) m)]
    have h : E + Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J ≤
        (G + N * T) * p ^ m := by
      rw [add_mul]
      omega
    exact_mod_cast h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ q, (a q).coeff 0 * v.coeff 0 ^ σ q.2 = (b q).coeff 0 := fun q => by
    rw [← hab q, WittVector.mul_coeff_zero, witt_vector_pow_zeroth_coeff]
  have h_nat_degree_bound : monomial I (1 : K) = monomial D 1 * monomial J 1 := by
    rw [monomial_mul_monomial, one_mul, ← hIJ]
  have h_main_claim :
      ev K _ a (monomial D (1 : K)) = ∏ i : Fin N with j ≤ i.val, (a (i, i)).coeff 0 ^ e := by
    simp only [D, monomial_sum_one, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← X_pow_eq_monomial, map_pow]
    congr 1
    exact aeval_X _ _
  have H_product_rule : (∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ e =
      (∏ i : Fin N with j ≤ i.val, (a (i, i)).coeff 0 ^ e) *
        v.coeff 0 ^ (e * ∑ i : Fin N with j ≤ i.val, σ i) := by
    rw [← Finset.prod_pow, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← house_zero_eq_zero_house_function_and_theta_polynomials (i, i)]
    ring
  have v_le_bound_expr : v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I (1 : K)) =
      (∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ e *
        (v.coeff 0 ^ E * ev K _ a (monomial J (1 : K))) := by
    rw [h_nat_degree_bound, map_mul, h_main_claim, H_product_rule, hGE]
    ring
  rw [v_le_bound_expr]
  exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (set_monotone_in_radius_gauss_norm_submodule _ total_coeff_degree h_prod_bound)

end bounded_height_framework.witt_vector_valuation_filtration

end
