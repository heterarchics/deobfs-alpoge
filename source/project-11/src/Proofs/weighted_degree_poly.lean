import Proofs.witt_vector_approximation_4

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open Fintype (card)

private theorem weight_degree_leq {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : mv_polynomial_weight_bounded w a P) (hab : a ≤ b) : mv_polynomial_weight_bounded w b P := fun d hd => (h d hd).trans hab

private theorem weight_degree_mul {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : mv_polynomial_weight_bounded w a P) (hQ : mv_polynomial_weight_bounded w b Q) : mv_polynomial_weight_bounded w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem weight_degree_X {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    mv_polynomial_weight_bounded w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem weight_degree_C {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    mv_polynomial_weight_bounded w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem weight_degree_pow {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : mv_polynomial_weight_bounded w a P) (k : ℕ) : mv_polynomial_weight_bounded w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using weight_degree_C (R := R) w 1
  | succ k ih => exact weight_degree_leq (by rw [pow_succ]; exact weight_degree_mul ih h) (by rw [Nat.succ_mul])

private theorem weight_degree_finprod {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, mv_polynomial_weight_bounded w (f i) (g i)) :
    mv_polynomial_weight_bounded w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weight_degree_C (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact weight_degree_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev uniform_degree_fn (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def dep_fun_of_option {ι : Type} (m : ℕ) (o : Option ι) : tree_node_tree_pullback_submodule (uniform_degree_fn ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def equiv_reindex_sum_type {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : number_field_height_closure.index_type_number_field_height_closure n m → tree_node_tree_pullback_submodule
    (uniform_degree_fn ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def p_power_weight_height_and_lattice_definitions (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : tree_node_tree_pullback_submodule dep) : ℕ := p ^ v.1.2

private theorem reindex_preserves_witt_polynomial (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v :
    number_field_height_closure.index_type_number_field_height_closure n m) :
    p_power_weight_height_and_lattice_definitions p (equiv_reindex_sum_type e v) = number_field_height_closure.power_weight_function p v := by
  rcases v with v | i
  · rfl
  · simp [p_power_weight_height_and_lattice_definitions, equiv_reindex_sum_type, number_field_height_closure.power_weight_function]

private theorem haar_measure_weight_eq {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : grid_index_type (uniform_degree_fn ι m)) :
    field_extension_degree p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (p_power_weight_height_and_lattice_definitions p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [field_extension_degree, monomial_weight, p_power_weight_height_and_lattice_definitions, uniform_degree_fn, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem ev_witt_X_is_coeff {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : witt_vector_family p κ A) (v : tree_node_tree_pullback_submodule dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_X]

private theorem ev_const_eq_algebra_map_number_field_approximation_and_witt_vectors {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : witt_vector_family p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_C]

private theorem ev_rename_eq {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : witt_vector_family p κ A) (g : τ → tree_node_tree_pullback_submodule dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_rename]
  rfl

private theorem teichmuller_coefficient_expansion {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v :
        number_field_height_closure.index_type_number_field_height_closure n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (equiv_reindex_sum_type e v).1.1).coeff (equiv_reindex_sum_type e v).1.2 =
      number_field_height_closure.eval_sum_elim_witt_vectors p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [equiv_reindex_sum_type, number_field_height_closure.eval_sum_elim_witt_vectors, WittVector.teichmuller_coeff_zero]

private theorem witt_pow_coeff_zero {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def def_split_exponent (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem split_exponent_bound {P k : ℕ} (c : ℤ) (hk : k ≤ P) : def_split_exponent P c k ≤ 2 * P * c.natAbs := by
  rw [def_split_exponent, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem pow_mul_eq_split_exponent {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ def_split_exponent P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, def_split_exponent]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring

private def def_lifted_polynomial (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : computable_with_exp_bound K (uniform_degree_fn ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (dep_fun_of_option m none) ^ def_split_exponent P (c i) (a i) *
    X (dep_fun_of_option m (some (e.symm i))) ^ a i

private theorem ev_lifted_polynomial_formula {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (uniform_degree_fn ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (def_lifted_polynomial K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, def_lifted_polynomial, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, ev_witt_X_is_coeff, ev_const_eq_algebra_map_number_field_approximation_and_witt_vectors, aeval_monomial]
  simp only [dep_fun_of_option, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (pow_mul_eq_split_exponent _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem lifted_polynomial_degree_bound {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) :
    mv_polynomial_weight_bounded (p_power_weight_height_and_lattice_definitions p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (def_lifted_polynomial K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine mv_polynomial_weight_bounded.finsum_x fun a ha => ?_
  refine weight_degree_leq (weight_degree_mul (weight_degree_C _ _) (weight_degree_finprod (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine weight_degree_leq (weight_degree_mul (weight_degree_pow (weight_degree_X _ _) _) (weight_degree_pow (weight_degree_X _ _) _)) ?_
  simp only [p_power_weight_height_and_lattice_definitions, dep_fun_of_option, pow_zero, mul_one]
  exact Nat.add_le_add (split_exponent_bound _ (hsupp a ha i)) (hsupp a ha i)

private def bounded_degree_polynomial_construction (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (elementary_transform_set : MvPolynomial (number_field_height_closure.index_type_number_field_height_closure n m) (MvPolynomial (Fin n) K)) :
    computable_with_exp_bound K (uniform_degree_fn ι m) :=
  X (dep_fun_of_option m none) ^ N₀ * ∑ b ∈ elementary_transform_set.support, def_lifted_polynomial K m P e c (elementary_transform_set.coeff b) *
    ∏ v ∈ b.support, X (equiv_reindex_sum_type e v) ^ b v

private theorem evaluation_identity_with_teichmuller {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (elementary_transform_set : MvPolynomial (number_field_height_closure.index_type_number_field_height_closure n m) (MvPolynomial (Fin n) K))
    (h_mem_span : ∀ b, elementary_transform_set.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (uniform_degree_fn ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (bounded_degree_polynomial_construction K m (p ^ m) N₀ e c elementary_transform_set) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (number_field_height_closure.eval_sum_elim_witt_vectors p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) elementary_transform_set := by
  rw [bounded_degree_polynomial_construction, map_mul, map_pow, ev_witt_X_is_coeff, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ev_lifted_polynomial_formula m e c _ (h_mem_span b) u u' t x h, map_prod]
  simp only [map_pow, ev_witt_X_is_coeff, teichmuller_coefficient_expansion, dep_fun_of_option, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem degree_bound_of_constructed_polynomial {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (elementary_transform_set : MvPolynomial (number_field_height_closure.index_type_number_field_height_closure n m) (MvPolynomial
        (Fin n) K))
    (h_mem_span : ∀ b, elementary_transform_set.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) (hW : mv_polynomial_weight_bounded (number_field_height_closure.power_weight_function p) κ elementary_transform_set) :
    mv_polynomial_weight_bounded (p_power_weight_height_and_lattice_definitions p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (bounded_degree_polynomial_construction K m (p ^ m) N₀ e c elementary_transform_set) := by
  refine weight_degree_mul (weight_degree_leq (weight_degree_pow (weight_degree_X _ _) N₀) (by simp [p_power_weight_height_and_lattice_definitions, dep_fun_of_option])) ?_
  refine mv_polynomial_weight_bounded.finsum_x fun b hb => weight_degree_mul (lifted_polynomial_degree_bound m e c _ (h_mem_span b)) ?_
  refine weight_degree_leq (weight_degree_finprod fun v _ => weight_degree_pow (weight_degree_X _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [reindex_preserves_witt_polynomial, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem product_of_powers_expansion {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight
        (number_field_height_closure.modified_weight p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [number_field_height_closure.modified_weight, Ne.symm hi]) (by simp)]
  simp only [number_field_height_closure.modified_weight, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem evaluation_of_weight_bounded_polynomial {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ D * p ^ m) (x : witt_vector_family p
        ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (multivariate_poly_lift p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [multivariate_poly_lift, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (number_field_height_closure.modified_weight p i) b) := by
    rw [product_of_powers_expansion, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, ev_witt_X_is_coeff, ev_rename_eq]
  simp only [zero_index_embedding, successor_index_embedding, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem main_degree_bound_theorem_witt_vector_approximation_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ D * p ^ m) (c : ι →
        ℤ) (ε N κ N' N₀ : ℕ)
    (hC : number_field_height_closure.submodule_eval_relation_prop p K (support_restricted_submodule_number_field_approximation_and_witt_vectors p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    teichmuller_lift_identity_witt_vector_approximation_2 p m K (multivariate_poly_lift p K e m D q) D k c ε N := by
  obtain ⟨elementary_transform_set, h_transform_set, elementary_transform, h_mem_span⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨bounded_degree_polynomial_construction K m (p ^ m) N₀ e (fun i => c (e.symm i)) elementary_transform_set, ?_, ?_⟩
  · have hW := degree_bound_of_constructed_polynomial N₀ κ e (fun i => c (e.symm i)) elementary_transform_set h_transform_set elementary_transform
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change field_extension_degree p 1 a ≤ _
    rw [haar_measure_weight_eq, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have h_pos_zero_two : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, witt_pow_coeff_zero,
        witt_pow_coeff_zero] at h0
    have group_convolution_form := h_mem_span A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [evaluation_of_weight_bounded_polynomial e m D q hD x _ hx',
      evaluation_identity_with_teichmuller N₀ e (fun i => c (e.symm i)) elementary_transform_set h_transform_set u u' t _ (fun i => h_pos_zero_two (e.symm i)),
      ← group_convolution_form, hsum, hN]
    ring

theorem trivial_base_case_concludes_iterative_bound : main_inductive_bound_prop := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ h_log_d_le_e h_det_norm_eq hV hq_remaining hqW eventually_near_zero e' ε N hK
  obtain ⟨morphism_evaluation_at_points, hF, cramer_rule_det_2⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have h_remaining_assumption : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ h_det_norm_eq
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine main_degree_bound_theorem_witt_vector_approximation_2 e m D _ q hq_remaining 0 0 0 (2 * (W * p ^ m)) 0 0
      (morphism_evaluation_at_points _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have factorization_eq_2 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (eventually_near_zero _ _)
    rw [hsum] at factorization_eq_2
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at factorization_eq_2
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine main_degree_bound_theorem_witt_vector_approximation_2 e m D _ q hq_remaining e' 0            _ _ _ N₀ factorization_eq_2 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine main_degree_bound_theorem_witt_vector_approximation_2 e m D _ q hq_remaining e' 1 _ _ _ 0 (cramer_rule_det_2 _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
