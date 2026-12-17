import Proofs.algebraic_independence_height

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds almost_complex_lattice_automorphic.N
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ}

def spanning_communicator_condition (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (c : ℕ) (ψ : K) : Prop :=
  ∀ O ∈ 𝒪, O.valuation (j ψ) = O.valuation z ^ c
structure bound_predicate (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (A N : ℕ) (a : K → ℕ) (t : Fin n → K) (Ψ : Finset K) : Prop where
  integer_matrix_one : ∀ O ∈ 𝒪, O.valuation z ≤ 1
  height_bound_implications : ∀ O ∈ 𝒪, (N : L)⁻¹ ∈ O
  t1 : ∀ O ∈ 𝒪, ∀ i, O.valuation (j (t i)) ≤ O.valuation z ^ a (t i)
  le : ∀ ψ ∈ Ψ, a ψ ≤ A
  u1 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation (j ψ) ≤ O.valuation z ^ a ψ) → spanning_communicator_condition j 𝒪 z (a ψ) ψ
  double_submodule_via_product : ∀ ψ ∈ Ψ, ∀ c, spanning_communicator_condition j 𝒪 z c ψ → spanning_communicator_condition j 𝒪 z (a ψ) ψ
  triple_product_of_t_minus_one_is_zero : ∀ ψ ∈ Ψ, ∀ ψ' ∈ Ψ, ψ - ψ' ∈ Ψ → a ψ ≤ a ψ' → a ψ ≤ a (ψ - ψ')
  u4 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation z = 1 → ∀ g ∈ lifting_data_pade_approximation_main O, (∀ i, g (j (t i)) = j (t i)) → g (j ψ) = j ψ) →
    (∀ O ∈ 𝒪, O.valuation z ^ A ≤ O.valuation (j ψ)) → spanning_communicator_condition j 𝒪 z (a ψ) ψ
def weight_data_structure_analytic_structural_axioms (x t : Fin n → K) (Ψ ker_cod_restrict B : Finset K) : Prop := ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L),
  (∀ i, ι (j (t i)) = j (t i)) → ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∧ ∀ i, ι (j (x i)) = j (x i)) ∨
    ∃ ψ ∈ Ψ, ∃ ψ' ∈ ker_cod_restrict, ∃ b ∈ B, (ι (j ψ) - j ψ) * j b = j ψ'
structure structure_equiv_lift (x : Fin n → K) (Ψ B : Finset K) (N : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop where
  mem : ∀ i, t i ∈ Ψ
  int : ∀ O : ValuationSubring K, (∀ i, t i ∈ O) → (N : K)⁻¹ ∈ O → ∀ i, x i ∈ O
  M_of : weight_data_structure_analytic_structural_axioms x t Ψ Ψ B
  ord : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) 𝒪 z A, bound_predicate j 𝒪 z A N a t Ψ → ∀ ψ ∈ Ψ, spanning_communicator_condition j 𝒪 z (a ψ) ψ
def monic_weighted_homogeneous_structure (x : Fin n → K) (Φ : Finset K) : Prop := ∃ (Ψ B : Finset K) (N : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ over_element_in_subring x) ∧
  (∀ b ∈ B, b ∈ over_element_in_subring x) ∧ ∀ a, ∃ t, structure_equiv_lift x Ψ B N a t

variable {j : K →+* L} {𝒪 : Set (ValuationSubring L)} {z : L} {A N : ℕ} {a : K → ℕ} {t x : Fin n → K} {Ψ Φ B : Finset K}

omit [CharZero K] in
theorem bound_predicate.mono (c : bound_predicate j 𝒪 z A N a t Ψ) {m N' : ℕ} {t' : Fin m → K} (triangular_action_conditions : 0 < N) (d : N' ∣ N) (h : ∀ i, ∃ k, t' i = t k)
    (s : Φ ⊆ Ψ) : bound_predicate j 𝒪 z A N' a t' Φ :=
  ⟨c.integer_matrix_one, fun O o => inverse_divisor_in_subring (c.height_bound_implications O o) triangular_action_conditions d, fun O o i => (h i).elim fun k e => e ▸ c.t1 O o k, fun ψ m => c.le ψ (s m),
    fun ψ m => c.u1 ψ (s m), fun ψ m => c.double_submodule_via_product ψ (s m), fun ψ m ψ' m' k => c.triple_product_of_t_minus_one_is_zero ψ (s m) ψ' (s m') (s k),
    fun ψ m u => c.u4 ψ (s m) fun O o e g i f => u O o e g i fun k => (h k).elim fun l e => e ▸ f l⟩

variable [IsAlgClosed K]

omit [CharZero K] in
theorem valuation_data_from_singletons (H : ∀ F, F ≠ 0 → monic_weighted_homogeneous_structure x {eval_ring_hom_transcendence_valuation_bounds_3 x F}) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ over_element_in_subring x) : monic_weighted_homogeneous_structure x Φ := by
  classical
  choose! s s1 s2 using fun φ (h : φ ∈ Φ) => conj (hΦ φ h).2
  obtain ⟨F, ackermann_13, hF⟩ := exists_nonvanishing_denominator (x := x) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact sub_mem (s1 φ m r h') (hΦ φ m).2
  obtain ⟨Ψ, B, N, sub, triangular_action_conditions, hΨ, hB, H⟩ := H F ackermann_13
  have mF := sub (Finset.mem_singleton_self _)
  have h1 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ ψ ∈ over_element_in_subring x := fun ψ h => (Finset.mem_union.1 h).elim (hΨ ψ) (hΦ ψ)
  have h2 : ∀ b ∈ B ∪ Finset.image (eval_ring_hom_transcendence_valuation_bounds_3 x F / ·) _, b ∈ over_element_in_subring x := fun b h =>
    (Finset.mem_union.1 h).elim (hB b) fun h => Finset.forall_mem_image.2 (fun d => hF d) b h
  refine ⟨_, _, N, Finset.subset_union_right, triangular_action_conditions, h1, h2, fun a => (H a).imp fun t iterated_power_tower_bounded_height_finiteness => ?_⟩
  have sp : weight_data_structure_analytic_structural_axioms x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (eval_ring_hom_transcendence_valuation_bounds_3 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, graded_alg_hom_iterated, e⟩ := iterated_power_tower_bounded_height_finiteness.M_of L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ graded_alg_hom_iterated, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (iterated_power_tower_bounded_height_finiteness.mem i), iterated_power_tower_bounded_height_finiteness.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := iterated_power_tower_bounded_height_finiteness.ord L j 𝒪 z A (c.mono triangular_action_conditions dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ over_element_in_subring x, j b ∈ O := fun O o b hb => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 hb (O.comap j) (iterated_power_tower_bounded_height_finiteness.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.integer_matrix_one O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.height_bound_implications O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o integer_matrix_one g pair_relation_preserves_integrality fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (value_group_mul_lt_one (valuation_le_instance (az O o b (h2 b hb))) (pair_relation_preserves_integrality _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, integer_matrix_one, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.integer_matrix_one O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (eval_ring_hom_transcendence_valuation_bounds_3 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_le_instance (az O o _ (hF φ (Finset.mem_union_left _ m'))))

omit [IsAlgClosed K] in
theorem le_one_of_le_enum (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (ackermann_13 : F ≠ 0) : monic_weighted_homogeneous_structure x {eval_ring_hom_transcendence_valuation_bounds_3 x F} := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 ackermann_13
  rw [eq_intCast, map_intCast]
  refine ⟨_, ∅, _, subset_rfl, Int.natAbs_pos.2 c0, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    intCast_mem _ c⟩, by simp, fun a => ⟨x, (·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.double_submodule_via_product ψ h 0 fun O o => ?_⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact integral_in_valuation_subring (k.height_bound_implications O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

omit [CharZero K] [IsAlgClosed K] [CharZero L] in
theorem valuation_multiplicative_height_bound_galois_descent (S : Multiset K) (h : ∀ q ∈ S, spanning_communicator_condition j 𝒪 z (a q) q) : spanning_communicator_condition j 𝒪 z (S.map a).sum S.prod := fun O o => by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons q S ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, map_mul, map_mul, pow_add,
      h q (Multiset.mem_cons_self _ _) O o, ih fun q m => h q (Multiset.mem_cons_of_mem m)]
omit [CharZero K] [IsAlgClosed K] [Field K] in
theorem prepend_element_to_fin_tuple (p : K) (t : Fin n → K) : ∃ T : Fin (n + 1) → K, T ∘ Fin.succ = t ∧
    ∀ q : K → Prop, (∀ i, q (T i)) ↔ q p ∧ ∀ i, q (t i) := ⟨Fin.cons p t, rfl, fun _ => Fin.forall_fin_succ⟩
omit [CharZero K] [IsAlgClosed K] in
theorem subring_membership_equiv_by_difference {S : Subring K} {p q : K} (h : p - q ∈ S) : p ∈ S ↔ q ∈ S :=
  ⟨fun m => sub_sub_cancel p q ▸ sub_mem m h, fun m => sub_add_cancel p q ▸ add_mem h m⟩

theorem step_at (sh : univariate_substitution_height_bound) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ over_element_in_subring x) → monic_weighted_homogeneous_structure x Φ)
    {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) (F : MvPolynomial (Fin (n + 1)) ℤ) (ackermann_13 : F ≠ 0) : monic_weighted_homogeneous_structure x {eval_ring_hom_transcendence_valuation_bounds_3 x F} := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, triangular_action_conditions, a1, a2, a3, hP, hA, hS, d1, d2, e⟩ := choose_bounded_ideal_data sh hx ackermann_13
  have az : ∀ b ∈ over_element_in_subring x', b ∈ over_element_in_subring x := fun b h => mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O o => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h O fun i => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (a1 i) O o
  have i_two_ge_one : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := prepend_element_to_fin_tuple y x'
    obtain ⟨b, c⟩ := (h (· ∈ integral_closure_with_rationals T)).1 (mem_adjoin_of_mem_transcendence_valuation_bounds T)
    exact (algebraic_independence_via_span hx (hA (integral_closure_with_rationals T) c b (by simpa using mem_adjoin_of_ratCast T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', sub, n_ne_zero, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) i_two_ge_one
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact sub_mem (hP p m).2 (hP q m').2⟩
  have relation_monotone_zero_level : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, cs⟩ : ∃ Ω : Finset K, ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (eval_ring_hom_transcendence_valuation_bounds_3 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (eval_ring_hom_transcendence_valuation_bounds_3 x F) (P ∪ Ψ), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have topologically_generates := mul_pos triangular_action_conditions n_ne_zero
  refine ⟨Ω, B, _, Finset.singleton_subset_iff.2 s0, topologically_generates, (cs _).2 ⟨⟨(algebraic_independence_implies_property hx).spectrum_ncard ackermann_13, aeval_in_subfield _ (T_i_in x) F⟩,
    fun p m => (hP p m).imp_right fun h => (subring_membership_equiv_by_difference (az _ h)).2 a2, fun ψ m => (hΨ ψ m).imp_right (az ψ)⟩,
    fun b h => az b (hB b h), fun a => ?_⟩
  obtain ⟨t, iterated_power_tower_bounded_height_finiteness⟩ := H a
  obtain ⟨p, mp, max_bound_bounded_arithmetic_instances_3_2⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := prepend_element_to_fin_tuple p t
  refine ⟨T, (hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (iterated_power_tower_bounded_height_finiteness.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := iterated_power_tower_bounded_height_finiteness.int O o' (inverse_divisor_in_subring h topologically_generates (dvd_mul_left _ _))
    exact hA O.toSubring this ((subring_membership_equiv_by_difference (S := O.toSubring) (mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hP p mp).2 O this)).1 o)
      (inverse_divisor_in_subring (A := O) h topologically_generates (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (iterated_power_tower_bounded_height_finiteness.M_of L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have l_fixes_vector_c : ∀ q ∈ P, ι (j q) = j q := fun q m => (relation_monotone_zero_level q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (subring_membership_equiv_by_difference (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have bracket_mul_vec_commute_phi := hA (((ι : L →+* L).comp j).eqLocus j) f2 (l_fixes_vector_c y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aeval_in_subfield _ bracket_mul_vec_commute_phi F, l_fixes_vector_c, f1⟩, bracket_mul_vec_commute_phi⟩
  have M := iterated_power_tower_bounded_height_finiteness.ord L j 𝒪 z A (c.mono topologically_generates (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have h_lattice_decomp : ∀ q ∈ P, spanning_communicator_condition j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.integer_matrix_one O o) (max_bound_bounded_arithmetic_instances_3_2 q m))
    obtain e | d := relation_monotone_zero_level q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.integer_matrix_one O o)
      (c.triple_product_of_t_minus_one_is_zero q (s1 q m) p (s1 p mp) (s2 _ d) (max_bound_bounded_arithmetic_instances_3_2 q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => spanning_communicator_condition j 𝒪 z (a ψ) ψ).2 ⟨c.double_submodule_via_product _ s0 (S.map a).sum fun O o => ?_, h_lattice_decomp, M⟩
  have h := inverse_divisor_in_subring (c.height_bound_implications O o) topologically_generates (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, integral_in_valuation_subring h triangular_action_conditions d1, integral_in_valuation_subring h triangular_action_conditions d2, one_pow, one_mul] at this
  exact this.trans (valuation_multiplicative_height_bound_galois_descent S (fun q m => h_lattice_decomp q (hS q m)) O o)

theorem monomial_to_poly (sh : univariate_substitution_height_bound) (n : ℕ) : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ over_element_in_subring x) → monic_weighted_homogeneous_structure x Φ := by
  induction n with
  | zero => exact fun x _ _ => valuation_data_from_singletons (le_one_of_le_enum x)
  | succ n ih => exact fun _ _ h => valuation_data_from_singletons (step_at sh ih h)

end almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
