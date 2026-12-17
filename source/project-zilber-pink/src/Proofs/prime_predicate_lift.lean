import Proofs.p_adic_transfer_properties
import Proofs.orthogonality_matrix_construction
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)

section
variable {P Q : ∀ p, transcendental_witness p → Prop} {p : ℕ} {v : transcendental_witness p} {a x : ℂ}
theorem isUnit'_monotone (h : group_action_analytic_solution P) (k : ∀ p v, p.Prime → P p v → Q p v) : group_action_analytic_solution Q :=
  let ⟨K, f, N, a, b⟩ := h; ⟨K, f, N, a, fun p c d V l l' s => k p _ c (b p c d V l l' s)⟩
theorem isUnit'_conj (h : group_action_analytic_solution P) (k : group_action_analytic_solution Q) : group_action_analytic_solution fun p v => P p v ∧ Q p v :=
  let ⟨K, _, M, a, b⟩ := h; let ⟨K', _, N, c, d⟩ := k
  ⟨K ⊔ K', inferInstance, M * N, Nat.mul_pos a c, fun p i j V l l' s =>
    ⟨b p i (mt (·.mul_right N) j) V l l' fun x m => s x (le_sup_left (a := K) m),
      d p i (mt (·.mul_left M) j) V l l' fun x m => s x (le_sup_right (b := K') m)⟩⟩
theorem prime_predicate_of (h : contraction_like_map P) : group_action_analytic_solution P := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p c d V l l' _ => a.2 p c d V l l'⟩⟩
theorem prime_predicate_bounded (N : ℕ) : group_action_analytic_solution fun p _ => N < p :=
  prime_predicate_of ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem finite_dim_number_field_valuation (K : filtration_structure_filtration_weight_decomposition) (f : FiniteDimensional ℚ K) : group_action_analytic_solution fun p v => weight_data_structure_analytic_structural_axioms K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem finite_index_pi {ι : Type} [Finite ι] {P : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, group_action_analytic_solution (P i)) : group_action_analytic_solution fun p v => ∀ i, P i p v := by
  have k : ∀ s : Finset ι, group_action_analytic_solution fun p v => ∀ i ∈ s, P i p v := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact isUnit'_monotone (prime_predicate_bounded 0) fun _ _ _ _ _ m => absurd m (Finset.notMem_empty _)
    | cons i s _ e => exact isUnit'_monotone (isUnit'_conj (h i) e) fun _ _ _ a => (Finset.forall_mem_cons _ _).2 a
  have := Fintype.ofFinite ι
  exact isUnit'_monotone (k .univ) fun _ _ _ a i => a i (Finset.mem_univ i)
theorem r_le_f_r (h : x ∈ v.V) : v.V.valuation x ≤ 1 := (v.V.valuation_le_one_iff x).2 h
theorem mem_of_valuation_le_one_2 (h : v.V.valuation x ≤ 1) : x ∈ v.V := (v.V.valuation_le_one_iff x).1 h
theorem submatrix_2 (h : x ∈ v.V) (k : v.V.valuation a < 1) : v.V.valuation (a * x) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' (r_le_f_r h)).trans_lt k
theorem divisibility_coprime_base (hp : p.Prime) {k : ℤ} (h : v.V.valuation k < 1) : (p : ℤ) ∣ k := by_contra fun n => by
  obtain ⟨s, t, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 n
  have := v.V.valuation.map_add_lt (submatrix_2 (intCast_mem _ s) v.lt) (submatrix_2 (intCast_mem _ t) h)
  rw [show (p : ℂ) * s + k * t = 1 by exact_mod_cast (by linear_combination e : (p : ℤ) * s + k * t = 1), map_one] at this
  exact lt_irrefl _ this
theorem not_dvd_implies_valuation_eq_one (hp : p.Prime) {k : ℤ} (h : ¬ (p : ℤ) ∣ k) : v.V.valuation k = 1 :=
  (r_le_f_r (intCast_mem _ k)).eq_of_not_lt (mt (divisibility_coprime_base hp) h)
theorem algebraic_element_in_some_valuation_ring (h : IsAlgebraic ℚ a) : group_action_analytic_solution fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine prime_predicate_of ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := r_le_f_r (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, not_dvd_implies_valuation_eq_one a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact mem_of_valuation_le_one_2 this
theorem algebraic_nonzero_unit_valuation (h : IsAlgebraic ℚ a) (n : a ≠ 0) : group_action_analytic_solution fun _ v => v.V.valuation a = 1 :=
  isUnit'_monotone (isUnit'_conj (algebraic_element_in_some_valuation_ring h) (algebraic_element_in_some_valuation_ring h.inv)) fun _ v _ k => (r_le_f_r k.1).eq_of_not_lt fun l => by
    have := submatrix_2 k.2 l
    rw [mul_inv_cancel₀ n, map_one] at this
    exact lt_irrefl _ this

def algebraic_conditions (v : transcendental_witness p) : Subring ℂ where
  carrier := {x | ∃ k : ℤ, ∃ y ∈ v.V, x = k + p * y}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  one_mem' := ⟨1, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k + k', y + y', add_mem m m', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨k, y, m, rfl⟩
    exact ⟨-k, -y, neg_mem m, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k * k', k * y' + y * (k' + p * y'), add_mem (mul_mem (intCast_mem _ k) m')
      (mul_mem m (add_mem (intCast_mem _ k') (mul_mem (natCast_mem _ p) m'))), by push_cast; ring⟩
theorem constructed_subring_le_valuation_ring : algebraic_conditions v ≤ v.V.toSubring := by
  rintro _ ⟨k, y, m, rfl⟩
  exact add_mem (intCast_mem v.V k) (mul_mem (natCast_mem v.V p) m)
theorem low_valuation_element_divisible_by_p (hp : p.Prime) (h : x ∈ algebraic_conditions v) (l : v.V.valuation x < 1) : ∃ y ∈ v.V, x = p * y := by
  obtain ⟨k, y, m, rfl⟩ := h
  obtain ⟨j, rfl⟩ := divisibility_coprime_base (v := v) (k := k) hp (by simpa using v.V.valuation.map_sub_lt l (submatrix_2 m v.lt))
  exact ⟨j + y, add_mem (intCast_mem _ j) m, by push_cast; ring⟩
theorem unit_valuation_element_has_inverse_in_subring (hp : p.Prime) (h : x ∈ algebraic_conditions v) (l : v.V.valuation x = 1) : x⁻¹ ∈ algebraic_conditions v := by
  have n : x ≠ 0 := fun e => by simp [e] at l
  obtain ⟨k, y, m, e⟩ := h
  obtain ⟨s, t, b⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (show ¬ _ ∣ k by
    rintro ⟨j, rfl⟩
    refine (submatrix_2 (add_mem (intCast_mem _ j) m) v.lt).ne (Eq.trans (congrArg _ ?_) l)
    rw [e]; push_cast; ring)
  have b' : (s : ℂ) * p + t * k = 1 := by exact_mod_cast b
  refine ⟨t, x⁻¹ * (s - t * y), mul_mem (mem_of_valuation_le_one_2 (by simp [l])) (sub_mem (intCast_mem _ s) (mul_mem (intCast_mem _ t) m)), ?_⟩
  field_simp
  linear_combination -b' - t * e
theorem residue_zero_iff_valuation_lt_one_etale_ring_hom (a : v.V) : IsLocalRing.residue v.V a = 0 ↔ v.V.valuation (a : ℂ) < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (v.V.valuation_lt_one_iff a)
theorem weighted_trace (hp : p.Prime) : CharP (IsLocalRing.ResidueField v.V) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue v.V) p).symm.trans ((residue_zero_iff_valuation_lt_one_etale_ring_hom _).2 v.lt))
open Polynomial in
theorem inst_mem_setOf (n : ℕ) : ∀ f : ℤ[X], f.natDegree = n → f ≠ 0 → aeval a f = 0 → ∃ g : ℤ[X], aeval a g = 0 ∧ aeval a g.derivative ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f d f_i_nonzero z
  by_cases e : aeval a f.derivative = 0
  · have k : f.natDegree ≠ 0 := fun k => by
      rw [eq_C_of_natDegree_eq_zero k] at z f_i_nonzero
      exact f_i_nonzero (by simpa using z)
    exact ih _ (d ▸ natDegree_derivative_lt k) _ rfl (mt derivative_eq_zero.1 k) e
  · exact ⟨f, z, e⟩
open Polynomial IntermediateField in
theorem single_coeff_in_valuation_ring (h : IsAlgebraic ℚ a) : group_action_analytic_solution fun _ v => a ∈ algebraic_conditions v := by
  obtain ⟨f, f_i_nonzero, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  obtain ⟨g, z, n⟩ := inst_mem_setOf _ f rfl f_i_nonzero z
  have al : IsAlgebraic ℚ (aeval a g.derivative) := mem_algebraicClosure_iff.1 (by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => zsmul_mem (pow_mem (mem_algebraicClosure_iff.2 h) i) _)
  refine isUnit'_monotone (isUnit'_conj (finite_dim_number_field_valuation ℚ⟮a⟯ (adjoin.finiteDimensional h.isIntegral)) (isUnit'_conj (algebraic_element_in_some_valuation_ring h) (algebraic_nonzero_unit_valuation al n))) fun p v hp ⟨s, m, u⟩ => ?_
  have := Fact.mk hp
  have := weighted_trace (v := v) hp
  obtain ⟨k, e⟩ := (bot_le (a := (ZMod.castHom (dvd_refl p) _).fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ p
    (x := IsLocalRing.residue v.V ⟨a, m⟩)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_zero_iff_valuation_lt_one_etale_ring_hom]; exact s a (mem_adjoin_simple_self ℚ a) m))
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  rw [map_intCast, ← map_intCast (IsLocalRing.residue v.V), ← sub_eq_zero, ← map_sub, residue_zero_iff_valuation_lt_one_etale_ring_hom] at e
  obtain ⟨κ, b⟩ := (g.map (algebraMap ℤ v.V)).binomExpansion ⟨a, m⟩ (k - ⟨a, m⟩)
  have b' := congrArg (v.V.subtype.toIntAlgHom) b
  simp only [derivative_map, eval_map_algebraMap, add_sub_cancel, map_add, map_mul, map_pow, ← aeval_algHom_apply, map_intCast, map_sub] at b'
  change _ = aeval a g + aeval a (derivative g) * (k - a) + κ * (k - a) ^ 2 at b'
  change v.V.valuation (k - a) < 1 at e
  rw [z, show aeval (k : ℂ) g = (eval k g : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval k g] at b'
  have w : v.V.valuation (aeval a (derivative g) + (k - a) * κ) = 1 :=
    (v.V.valuation.map_add_eq_of_lt_left (u ▸ submatrix_2 κ.2 e)).trans u
  obtain ⟨j, c⟩ := divisibility_coprime_base (v := v) (k := eval k g) hp (by
    refine Eq.trans_lt (congrArg _ ?_) (submatrix_2 (mem_of_valuation_le_one_2 w.le) e)
    rw [b']; ring)
  have n' : aeval a (derivative g) + (k - a) * κ ≠ 0 := fun e => by simp [e] at w
  refine ⟨k, -(j * (aeval a (derivative g) + (k - a) * κ)⁻¹), neg_mem (mul_mem (intCast_mem _ j) (mem_of_valuation_le_one_2 (by simp [w]))), ?_⟩
  rw [c] at b'
  push_cast at b'
  field_simp
  linear_combination b'
end

section
variable {A : Type} [CommRing A] {S : Subring A} {l m o : Type} {n : ℕ}
def matrix_entries_in_subring_factorization_bound_matrix_iterates (S : Subring A) (M : Matrix l m A) : Prop := ∀ i j, M i j ∈ S
def vector_entries_in_subring (S : Subring A) (x : l → A) : Prop := ∀ i, x i ∈ S
variable {M M' : Matrix l m A} {x : m → A}
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.add (h : matrix_entries_in_subring_factorization_bound_matrix_iterates S M) (k : matrix_entries_in_subring_factorization_bound_matrix_iterates S M') : matrix_entries_in_subring_factorization_bound_matrix_iterates S (M + M') := fun i j => add_mem (h i j) (k i j)
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.sub_2 (h : matrix_entries_in_subring_factorization_bound_matrix_iterates S M) (k : matrix_entries_in_subring_factorization_bound_matrix_iterates S M') : matrix_entries_in_subring_factorization_bound_matrix_iterates S (M - M') := fun i j => sub_mem (h i j) (k i j)
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.smul (h : matrix_entries_in_subring_factorization_bound_matrix_iterates S M) {t : A} (k : t ∈ S) : matrix_entries_in_subring_factorization_bound_matrix_iterates S (t • M) := fun i j => mul_mem k (h i j)
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.le {S' : Subring A} (h : matrix_entries_in_subring_factorization_bound_matrix_iterates S M) (k : S ≤ S') : matrix_entries_in_subring_factorization_bound_matrix_iterates S' M := fun i j => k (h i j)
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.ad {L : structure_alt_jac n} {x : Fin n → A} (h : vector_entries_in_subring S x) : matrix_entries_in_subring_factorization_bound_matrix_iterates S (ad L A x) := fun i j => by
  rw [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
variable [Fintype m]
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.mul {N : Matrix m o A} (h : matrix_entries_in_subring_factorization_bound_matrix_iterates S M) (k : matrix_entries_in_subring_factorization_bound_matrix_iterates S N) : matrix_entries_in_subring_factorization_bound_matrix_iterates S (M * N) := fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.fin_enum_to_poly_ring (h : matrix_entries_in_subring_factorization_bound_matrix_iterates S M) (k : vector_entries_in_subring S x) : vector_entries_in_subring S (M *ᵥ x) := fun i => sum_mem fun a _ => mul_mem (h i a) (k a)
variable [DecidableEq m] {M : Matrix m m A}
omit [Fintype m] in
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2 : matrix_entries_in_subring_factorization_bound_matrix_iterates S (1 : Matrix m m A) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.det (h : matrix_entries_in_subring_factorization_bound_matrix_iterates S M) : M.det ∈ S := by
  rw [det_apply']; exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
theorem matrix_entries_in_subring_factorization_bound_matrix_iterates.unique_solution_bound (h : matrix_entries_in_subring_factorization_bound_matrix_iterates S M) {t : A} (k : t ∈ S) (e : t * M.det = 1) (b : vector_entries_in_subring S (M *ᵥ x)) : vector_entries_in_subring S x := fun i => by
  have : x = t • cramer M (M *ᵥ x) := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_smul, e, one_mulVec, one_smul]
  rw [this]
  refine mul_mem k (matrix_entries_in_subring_factorization_bound_matrix_iterates.det fun a c => ?_)
  rw [updateCol_apply]; split_ifs; exacts [b a, h a c]
end

theorem diophantine_union {ι Y : Type} [Fintype ι] (μ : Y → ι → ℚ) : ∃ (J : Type) (_ : Fintype J) (a : J → Y) (Λ : Matrix J ι ℚ),
    ∀ y, μ y = ∑ j, (Λ *ᵥ μ y) j • μ (a j) := by
  classical
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ (Set.range μ)
  have := i.finite
  have := Fintype.ofFinite b
  choose a ha using fun j : b => s j.2
  obtain ⟨g, k⟩ := (Fintype.linearCombination ℚ (Subtype.val : b → _)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c e => funext (Fintype.linearIndependent_iff.1 i c e))
  refine ⟨b, inferInstance, a, LinearMap.toMatrix' g, fun y => ?_⟩
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ (v := (Subtype.val : b → _)) (x := μ y)).1 (by
    rw [Subtype.range_val, e]; exact Submodule.subset_span ⟨y, rfl⟩)
  rw [LinearMap.toMatrix'_mulVec, show g (μ y) = c from h ▸ LinearMap.congr_fun k c]
  simp only [ha, h]
theorem det_linear_matrix_expansion {n : ℕ} (T q Y r : sq_matrix n ℂ) : ∃ c : (Fin n → Fin n × Fin n) → ℂ, ∀ B : sq_matrix n ℂ,
    (T * B * q + Y * B * r).det = ∑ f, c f * ∏ i, B (f i).1 (f i).2 := by
  refine ⟨fun f => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ i, (T (σ i) (f i).1 * q (f i).2 i + Y (σ i) (f i).1 * r (f i).2 i), fun B => ?_⟩
  have e : ∀ a b, (T * B * q + Y * B * r) a b = ∑ t : Fin n × Fin n, (T a t.1 * q t.2 b + Y a t.1 * r t.2 b) * B t.1 t.2 := fun a b => by
    simp only [Matrix.add_apply, mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [det_apply', e]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm
theorem floor_log_theta_inverse_over_f {F J : Type} [Field F] [Fintype J] (S : Finset F) {k d : ℕ} (Q : J → MvPolynomial (Fin k) F) (h : ∀ j, Q j ≠ 0)
    (b : ∀ j, (Q j).totalDegree ≤ d) (c : Fintype.card J * d < S.card) : ∃ Z : Finset (Option J × (Fin k → F)), Z.card < 2 * S.card ^ k ∧
      ∀ u, (∀ i, u i ∈ S) → (none, u) ∈ Z ∧ ∀ j, MvPolynomial.eval u (Q j) = 0 → (some j, u) ∈ Z := by
  classical
  have s0 : 0 < S.card := (Nat.zero_le _).trans_lt c
  let N := fun j => (Fintype.piFinset fun _ : Fin k => S).filter fun f => MvPolynomial.eval f (Q j) = 0
  have e : ∀ j, (N j).card * S.card ≤ d * S.card ^ k := fun j => by
    have := MvPolynomial.schwartz_zippel_totalDegree (h j) S
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul_right _ (b j))
  refine ⟨(Fintype.piFinset fun _ => S).image (none, ·) ∪ Finset.univ.biUnion fun j => (N j).image (some j, ·), ?_, fun u m =>
    ⟨by simp [m], fun j z => by simp [N, m, z]⟩⟩
  refine ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))).trans_lt ?_
  rw [Fintype.card_piFinset_const, two_mul, add_lt_add_iff_left]
  refine lt_of_mul_lt_mul_right (a := S.card) ?_ s0.le
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => e j).trans_lt ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm (_ ^ k)]
  exact mul_lt_mul_of_pos_right c (by positivity)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d d' M n : ℕ} {α β : sq_matrix D.n ℚ} {v : transcendental_witness p}
theorem mul_integral_extension_automorphism_2 (A B : sq_matrix n ℤ) : map_int_to_rat (A * B) = map_int_to_rat A * map_int_to_rat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem norm_one_integral_extension_automorphism : map_int_to_rat (1 : sq_matrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem norm_injective : Function.Injective (map_int_to_rat : sq_matrix n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem mul_integral_extension_automorphism_4 (α β : sq_matrix n ℚ) : le_pow_base_bound (α * β) = le_pow_base_bound α * le_pow_base_bound β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem one_integral_extension_automorphism : le_pow_base_bound (1 : sq_matrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem hom_composition_action (α β : sq_matrix D.n ℚ) (y) : transpose_2 (α * β) y = transpose_2 α (transpose_2 β y) := (congrArg (· *ᵥ y) (rat_det_mul α β)).trans (mulVec_mulVec ..).symm
theorem hom_identity_action (y) : transpose_2 (1 : sq_matrix D.n ℚ) y = y := (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)
theorem hom_compose (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨L.parabolic_automorphism_structure.mul h.1 h'.1, fun y a => Set.mem_of_eq_of_mem (hom_composition_action α β y) (h.2 _ (h'.2 y a))⟩
theorem hom_one_x : D.Hom D 1 := ⟨fun x => by simp, fun y a => Set.mem_of_eq_of_mem (hom_identity_action y) a⟩
theorem den_one_iff_int_mul {α : sq_matrix n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, map_int_to_rat A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem iff_integral_extension_automorphism : multiplier_structure D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, map_int_to_rat A = (d : ℚ) • α) ∧
    ∃ A, map_int_to_rat A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨den_one_iff_int_mul.2 h4 i j, den_one_iff_int_mul.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, den_one_iff_int_mul.1 fun i j => (h4 i j).1, den_one_iff_int_mul.1 fun i j => (h4 j i).2⟩
theorem right_inv_2 (h : multiplier_structure D D d α) : α * α⁻¹ = 1 := (iff_integral_extension_automorphism.1 h).2.1
theorem left_inv_2 (h : multiplier_structure D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (right_inv_2 h)
theorem hom_inverse_involutive (h : multiplier_structure D D d α) : α⁻¹⁻¹ = α := inv_eq_right_inv (left_inv_2 h)
theorem inv_integral_extension_automorphism (h : multiplier_structure D D d α) : multiplier_structure D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := iff_integral_extension_automorphism.1 h
  exact ⟨h0, h3, _, h2, h1, left_inv_2 h, fun i j => ⟨den_one_iff_int_mul.2 h5 i j, den_one_iff_int_mul.2 h4 j i⟩⟩
theorem mul_integral_extension_automorphism_3 (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' β) : multiplier_structure D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := iff_integral_extension_automorphism.1 h
  obtain ⟨g_at_base, g1, g2, eta2_over_eta3_cubed, ⟨A', analytic_zeta_polynomial_dependence_result⟩, B', integer_null_vector_existence_result⟩ := iff_integral_extension_automorphism.1 h'
  rw [iff_integral_extension_automorphism, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 g_at_base, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], hom_compose h2 g2, hom_compose eta2_over_eta3_cubed h3,
    ⟨A * A', by rw [mul_integral_extension_automorphism_2, h4, analytic_zeta_polynomial_dependence_result, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [mul_integral_extension_automorphism_2, h5, integer_null_vector_existence_result, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem norm_one_is_unit (h : 0 < d) : multiplier_structure D D d 1 := ⟨h, hom_one_x, 1, hom_one_x, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem unit_mul_inv_eq_one_sieve_and_relation_foundation (h : multiplier_structure D D d α) : le_pow_base_bound α * le_pow_base_bound α⁻¹ = 1 := by rw [← mul_integral_extension_automorphism_4, right_inv_2 h, one_integral_extension_automorphism]
theorem norm_of_unit_mul_inv_eq_one (h : multiplier_structure D D d α) : le_pow_base_bound α⁻¹ * le_pow_base_bound α = 1 := by rw [← mul_integral_extension_automorphism_4, left_inv_2 h, one_integral_extension_automorphism]
theorem eval_eq_scalar_mul (γ : gl_int D.n) (y : vec_2 D.n ℝ) : transpose_2 (map_int_to_rat γ.1) y = multiplicative_action_instance γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem map_ad_map {L : structure_alt_jac n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : vec_2 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
theorem unit_norm_lift (h : multiplier_structure D D d α) {A B : sq_matrix D.n ℤ} (e : map_int_to_rat A = α) (e' : map_int_to_rat B = α⁻¹) : ∃ γ, preserves_structure D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 h
  have i : A * B = 1 := norm_injective (by rw [mul_integral_extension_automorphism_2, e, e', h1, norm_one_integral_extension_automorphism])
  let γ : gl_int D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, multiplicative_action_instance γ y = transpose_2 α y := fun y => e ▸ (eval_eq_scalar_mul γ y).symm
  have z : ∀ x, map_int_to_rat (ad D.L ℤ x) = ad D.L ℚ (cast_vec_int_to_rat x) := map_ad_map (Int.castRingHom ℚ)
  refine ⟨γ, ⟨fun x => norm_injective ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((hom_composition_action _ _ y).symm.trans (by rw [h1, hom_identity_action]))⟩⟩, rfl⟩
  rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem weight_and_action (h : multiplier_structure D D d α) : L.parabolic_automorphism_structure D.L (le_pow_base_bound α) := fun x => by
  have e : ∀ i, le_pow_base_bound α * ad_linear_map_simultaneous_diagonalization_lie D.L ℂ (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie D.L ℂ (le_pow_base_bound α *ᵥ Pi.single i 1) * le_pow_base_bound α := fun i => by
    have := congrArg le_pow_base_bound (h.2.1.1 (Pi.single i 1))
    rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (map_ad_map (Rat.castHom ℂ) _).symm)).trans
      (this.trans (congrArg (· * le_pow_base_bound α) ((map_ad_map (Rat.castHom ℂ) _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    · simp
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem linear_map_norm_smul (α : sq_matrix D.n ℚ) (y) : unit_conjugate (transpose_2 α y) = le_pow_base_bound α *ᵥ unit_conjugate y :=
  (mat_vec_mul_commutes_real_embedding _ y).trans (congrArg (· *ᵥ unit_conjugate y) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
theorem norm_is_integral_at_p (hp : p.Prime) (c : d.Coprime p) (h : multiplier_structure D D d α) : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound α) := fun i j => by
  obtain ⟨d0, -, -, -, ⟨A, e⟩, -⟩ := iff_integral_extension_automorphism.1 h
  have k := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  have := mul_mem (unit_valuation_element_has_inverse_in_subring hp (intCast_mem (algebraic_conditions v) (d : ℤ)) (not_dvd_implies_valuation_eq_one hp (mt Int.natCast_dvd_natCast.1
    (hp.coprime_iff_not_dvd.1 c.symm)))) (intCast_mem _ (A i j))
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at k
  rwa [k, Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d0.ne')] at this
theorem cauchy_seq_rat_is_int (hp : p.Prime) {α : sq_matrix n ℚ} (h : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound α)) (k : ℕ) : (∃ A, map_int_to_rat A = (p ^ k : ℚ) • α) → ∃ A, map_int_to_rat A = α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro ⟨A, e⟩
    have : ∀ i j, (p : ℤ) ∣ A i j := fun i j => divisibility_coprime_base (v := v) hp (by
      refine Eq.trans_lt (congrArg _ ?_) (submatrix_2 (mul_mem (pow_mem (natCast_mem _ p) k) (h i j)) v.lt)
      simpa [pow_succ', mul_assoc] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))
    choose B b using this
    refine ih ⟨of B, Matrix.ext fun i j => mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) ?_⟩
    simpa [pow_succ', mul_assoc, b] using congrFun₂ e i j
theorem eqv_implies_congruent_mod (c : M.Coprime p) {A B : sq_matrix n ℤ} (h : Eqv p M (map_int_to_rat A) (map_int_to_rat B)) : congruent_mod_n M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := h
  refine (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  have := congrFun₂ e i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at this ⊢
  exact_mod_cast this
theorem equiv_symm_inner_product_convergence {α β : sq_matrix n ℚ} (h : Eqv p M α β) : Eqv p M β α :=
  let ⟨k, A, e⟩ := h; ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (map_neg (Int.castRingHom ℚ).mapMatrix A).symm⟩
theorem coe_int_smul_compat (k : ℤ) (A : sq_matrix n ℤ) : map_int_to_rat (k • A) = (k : ℚ) • map_int_to_rat A := Matrix.ext fun i j => Int.cast_mul k (A i j)
theorem equiv_trans_inner_product_convergence {α β γ : sq_matrix n ℚ} (h : Eqv p M α β) (h' : Eqv p M β γ) : Eqv p M α γ :=
  let ⟨k, A, e⟩ := h; let ⟨k', A', e'⟩ := h'
  ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A', by
    rw [show map_int_to_rat (_ + _) = map_int_to_rat _ + map_int_to_rat _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, coe_int_smul_compat, coe_int_smul_compat]
    push_cast
    linear_combination (norm := module) (p : ℚ) ^ k' • e + (p : ℚ) ^ k • e'⟩
theorem eqv_mul_left {α β γ : sq_matrix n ℚ} {j : ℕ} (g : ∃ A, map_int_to_rat A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (γ * α) (γ * β) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨j + k, B * A, by rw [mul_integral_extension_automorphism_2, b, ← mul_smul_comm, ← e, smul_mul_smul_comm, mul_sub, pow_add, Nat.cast_pow]⟩
theorem eqv_mul_right {α β γ : sq_matrix n ℚ} {j : ℕ} (g : ∃ A, map_int_to_rat A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (α * γ) (β * γ) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨k + j, A * B, by rw [mul_integral_extension_automorphism_2, b, ← smul_mul_assoc, ← e, smul_mul_smul_comm, sub_mul, pow_add, Nat.cast_pow]⟩
theorem eqv_of_dvd {α β : sq_matrix n ℚ} {N : ℕ} (d : N ∣ M) (h : Eqv p M α β) : Eqv p N α β :=
  let ⟨k, A, e⟩ := h; let ⟨c, b⟩ := d
  ⟨k, (c : ℤ) • A, by rw [e, coe_int_smul_compat, smul_smul, b]; push_cast; rfl⟩
theorem lift_to_set_member (hp : p.Prime) (c : M.Coprime p) {j j' : ℕ} (h : multiplier_structure D D (p ^ j) α) (h' : multiplier_structure D D (p ^ j') β) (e : Eqv p M α β)
    (m : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound (α⁻¹ * β))) (m' : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound (β⁻¹ * α))) : ∃ γ ∈ D.tag_of M, β = α * map_int_to_rat γ.1 := by
  have k := mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism h) h'
  obtain ⟨-, -, -, -, a, b⟩ := iff_integral_extension_automorphism.1 k
  rw [← pow_add, Nat.cast_pow] at a b
  obtain ⟨A, a⟩ := cauchy_seq_rat_is_int hp m _ a
  obtain ⟨B, b⟩ := cauchy_seq_rat_is_int hp (by rwa [Matrix.mul_inv_rev, hom_inverse_involutive h]) _ b
  obtain ⟨γ, g, rfl⟩ := unit_norm_lift k a b
  refine ⟨γ, Subgroup.subset_closure ⟨g, eqv_implies_congruent_mod c ?_⟩, by rw [a, ← mul_assoc, right_inv_2 h, one_mul]⟩
  rw [a, norm_one_integral_extension_automorphism, ← left_inv_2 h]
  exact eqv_mul_left (iff_integral_extension_automorphism.1 h).2.2.2.2.2 (equiv_symm_inner_product_convergence e)
theorem coprime_power_reduction (hp : p.Prime) {j : ℕ} (h : multiplier_structure D D (p ^ j) α) (k : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((p : ℂ) • le_pow_base_bound α)) : ∃ A, map_int_to_rat A = (p : ℚ) • α :=
  let ⟨A, e⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
  cauchy_seq_rat_is_int hp (fun i j => by simpa using k i j) j ⟨(p : ℤ) • A, by rw [coe_int_smul_compat, e, smul_comm]; push_cast; rfl⟩
theorem matrix_subring_membership_preserved {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring A) : group_action_analytic_solution fun _ v => matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) A :=
  finite_index_pi fun i => finite_index_pi fun j => single_coeff_in_valuation_ring (mem_algebraicClosure_iff.1 (h i j))
theorem rational_matrix_maps_to_subring {l m : Type} (A : Matrix l m ℚ) : matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring (A.map Rat.cast) := fun _ _ => SubfieldClass.ratCast_mem algebraic_closure_Q_in_C _
end

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
