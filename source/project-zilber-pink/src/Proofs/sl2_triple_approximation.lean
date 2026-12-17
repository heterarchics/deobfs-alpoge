import Proofs.sl2_triple_approximation_2
import Proofs.galois_ring_automorphism
import Proofs.diophantine_valuation_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A Polynomial IntermediateField
variable {D : data_bundle_almost_complex_lattice_automorphic} {K K' : Type} [Field K] [Field K']

theorem exists_prime_embedding_into_rationals [CharZero K] [FiniteDimensional ℚ K] : ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ Nonempty (K →+* ℚ_[r]) := by
  have den : ∀ p : ℚ[X], ∃ N : ℤ, N ≠ 0 ∧ ∃ q : ℤ[X], q.map (algebraMap ℤ ℚ) = N * p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      obtain ⟨x, x0, u, a⟩ := a
      obtain ⟨y, y0_in_domain_X, w, b⟩ := b
      exact ⟨x * y, mul_ne_zero x0 y0_in_domain_X, y * u + x * w, by simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_intCast, a, b]; push_cast; ring⟩
    | monomial k a => exact ⟨a.den, by simp, monomial k a.num, by
        rw [map_monomial, ← map_intCast (C : ℚ →+* ℚ[X]), C_mul_monomial, Int.cast_natCast, Rat.den_mul_eq_num]; rfl⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic α)).exists_integral_multiple
  have top : ⊤ ≤ ℚ⟮d • α⟯ := hα ▸ adjoin_simple_le_iff.2 (by
    have := mul_mem (inv_mem (intCast_mem _ d)) (mem_adjoin_simple_self ℚ (d • α))
    rwa [show (d : K)⁻¹ * d • α = α by rw [zsmul_eq_mul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 d0)]] at this)
  generalize d • α = θ at i top
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have sp : ((minpoly ℤ θ).map (algebraMap ℤ ℚ)).Separable := e ▸ Algebra.IsSeparable.isSeparable ℚ θ
  obtain ⟨c, h⟩ := H.polynomial_degree_bounds_approximation.p_prime_in_ring _ (minpoly.monic i) (minpoly.natDegree_pos i) sp
  obtain ⟨u, w, b⟩ := sp
  obtain ⟨x, x0, u, hu⟩ := den u
  obtain ⟨y, y0_in_domain_X, w, hw⟩ := den w
  replace b : y * u * minpoly ℤ θ + x * w * derivative (minpoly ℤ θ) = (x * y : ℤ) := map_injective _ (algebraMap ℤ ℚ).injective_int (by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_intCast, hu, hw, ← derivative_map]
    push_cast; linear_combination (x * y : ℚ[X]) * b)
  obtain ⟨l, a, lp, l1, choice_q_H_pi_bound, -, -, m_divisible_by_three⟩ := h ((x * y).natAbs + 16) _ (by omega) (mul_ne_zero x0 y0_in_domain_X) (by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.le_add_right _ 16).trans Nat.lt_two_pow_self.le)
  have := Fact.mk lp
  have ev : ∀ p : ℤ[X], ‖aeval (a : ℤ_[l]) p‖ < 1 ↔ (l : ℤ) ∣ p.eval a := fun p => by
    rw [show aeval (a : ℤ_[l]) p = (p.eval a : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval a p, PadicInt.norm_int_lt_one_iff_dvd]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := minpoly ℤ θ) (a := (a : ℤ_[l])) (by
    rw [(PadicInt.norm_le_one _).eq_or_lt.resolve_right (mt (ev (derivative _)).1 fun k => choice_q_H_pi_bound (by
      have := congrArg (eval a) b
      rw [eval_add, eval_mul, eval_mul (q := derivative _), eval_intCast, Int.cast_id] at this
      exact this ▸ (m_divisible_by_three.mul_left _).add (k.mul_left _))), one_pow]
    exact (ev _).2 m_divisible_by_three)
  exact ⟨l, this, by omega, ⟨((adjoin.powerBasis (i.tower_top (A := ℚ))).lift (algebraMap ℤ_[l] ℚ_[l] z) (by
    rw [adjoin.powerBasis_gen, minpoly_gen, e, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero])).toRingHom.comp
      ((RingHom.id K).codRestrict ℚ⟮θ⟯ fun _ => top trivial)⟩⟩

section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {b : V → V → V} {b' : V' → V' → V'} {Z : Fin 3 → Fin 3 → V} (Φ : V →+ V')
theorem projection_pair_data.map (h : projection_pair_data b Z) {P : V → Prop} (m : ∀ i j, P (Z i j)) (c : ∀ x y, P x → P y → P (b x y) ∧ b' (Φ x) (Φ y) = Φ (b x y)) :
    projection_pair_data b' fun i j => Φ (Z i j) := fun i j d => ⟨by
  rw [(c _ _ (m _ _) (m _ _)).2, (c _ _ (m _ _) (c _ _ (m _ _) (m _ _)).1).2, (h i j d).1, map_neg, map_add], fun k p q => by
  simp only [(c _ _ (m _ _) (m _ _)).2, (h i j d).2 k p q, map_zero, and_self]⟩
theorem projection_pair_data.of_injective_map (h : projection_pair_data b' fun i j => Φ (Z i j)) (n : Function.Injective Φ) (c : ∀ x y, b' (Φ x) (Φ y) = Φ (b x y)) : projection_pair_data b Z :=
  fun i j d => by simpa only [c, ← map_add, ← map_neg, n.eq_iff, map_eq_zero_iff Φ n] using h i j d
end
theorem map_ad_map (φ : K →+* K') (x y : vec_2 D.n K) : ad D.L K' (φ ∘ x) *ᵥ φ ∘ y = φ ∘ (ad D.L K x *ᵥ y) := _root_.funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem main_theorem_27 {n : ℕ} {W : Submodule K (vec_2 n K)} (h : ∀ i, Pi.single i 1 ∈ W) : W = ⊤ := eq_top_iff.2 fun x _ =>
  pi_eq_sum_univ' x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
theorem irreducible_triple_structure.up {Z} (h : irreducible_triple_structure D Z) (φ : K →+* K') : irreducible_triple_structure D fun i j => φ ∘ Z i j :=
  ⟨h.rel.map (φ.toAddMonoidHom.compLeft _) (P := fun _ => True) (fun _ _ => trivial) fun x y _ _ => ⟨trivial, map_ad_map φ x y⟩, fun W a b =>
    main_theorem_27 fun i => Set.mem_of_eq_of_mem (_root_.funext fun k => by simp [Pi.single_apply]) ((h.all (W.comap
      (⟨(φ.toAddMonoidHom.compLeft _).toAddHom, fun c x => _root_.funext fun _ => map_mul φ _ _⟩ : _ →ₛₗ[φ] _)) a fun x y m =>
        show φ ∘ _ ∈ W from map_ad_map φ x y ▸ b _ _ m).ge (x := Pi.single i 1) trivial)⟩
theorem irreducible_triple_structure.teichmuller_downward [Algebra K K'] {Z} (h : irreducible_triple_structure D fun i j => algebraMap K K' ∘ Z i j) : irreducible_triple_structure D (K := K) Z := by
  refine ⟨h.rel.of_injective_map ((algebraMap K K').toAddMonoidHom.compLeft _) (algebraMap K K').injective.comp_left (map_ad_map _), fun W a b => ?_⟩
  obtain ⟨U, hU⟩ : ∃ U : Submodule K' (vec_2 D.n K'), ∀ v, v ∈ U ↔ ∀ l : K' →ₗ[K] K, l ∘ v ∈ W :=
    ⟨⟨⟨⟨{v | ∀ l : K' →ₗ[K] K, l ∘ v ∈ W}, fun p q l => Set.mem_of_eq_of_mem (_root_.funext fun _ => map_add l _ _) (W.add_mem (p l) (q l))⟩, fun l =>
      Set.mem_of_eq_of_mem (_root_.funext fun _ => map_zero l) W.zero_mem⟩, fun c v p l => p (l ∘ₗ LinearMap.mulLeft K c)⟩, fun _ => Iff.rfl⟩
  have k : ∀ (l : K' →ₗ[K] K) (x : vec_2 D.n K), l ∘ algebraMap K K' ∘ x = l 1 • x := fun l x => _root_.funext fun i => by
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  have := h.all U ((hU _).2 fun l => k l _ ▸ W.smul_mem _ a) fun y => (main_theorem_27 (W := (E.mod_three_cancellation_stabilizer.compatible_embedding_structure (U : Set _) U).comap (ad_linear_map_simultaneous_diagonalization_lie D.L K'))
    fun i v m => (hU _).2 fun l => Set.mem_of_eq_of_mem (_root_.funext fun p => by
      simp [← ad_eq_linear_map, ad, mulVec, dotProduct, Pi.single_apply, ← zsmul_eq_mul]) (b (Pi.single i 1) _ ((hU v).1 m l))).ge (x := y) trivial
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := K'))
  exact eq_top_iff.2 fun x _ => by simpa only [k, e, one_smul] using (hU _).1 (this.ge (x := algebraMap K K' ∘ x) trivial) l

theorem lie_bracket_eigenvector_identity {e f y : vec_2 D.n ℂ} (h1 : B D.L (B D.L e f) e = (2 : ℂ) • e) (h2 : B D.L (B D.L e f) f = -(2 : ℂ) • f) (h3 : B D.L f y = 0)
    (h4 : B D.L (B D.L e f) y = -y) : B D.L e (B D.L e y) = 0 ∧ B D.L f (B D.L e y) = y := by
  have k : B D.L f (B D.L e y) = y := by rw [b_jacobi_identity, h3, b_antisymmetric f e, map_zero, add_zero, map_neg, LinearMap.neg_apply, h4, neg_neg]
  have c : ∀ u v, B D.L u * B D.L v - B D.L v * B D.L u = B D.L (B D.L u v) := fun u v =>
    LinearMap.ext fun w => sub_eq_of_eq_add (b_jacobi_identity u v w)
  have n : ∀ {u} {m : ℤ}, m ≠ 0 → B D.L (B D.L e f) u = (m : ℂ) • u → IsNilpotent (B D.L u) := fun m0 h =>
    (eigenvector_implies_nilpotent_ad m0 (E.p_adic_complete_regular.mem_wt_iff_eigenvalue.2 h)).map toLinAlgEquiv'
  refine ⟨inj (c f e) (by rw [c, b_antisymmetric f e, map_neg, LinearMap.neg_apply, h2, neg_smul, neg_neg, two_smul, map_add])
    (by rw [c, b_antisymmetric f e, map_neg, LinearMap.neg_apply, h1, two_smul, map_neg, map_add]) (n (m := -2) (by decide) (by simpa using h2))
    (n (m := 2) (by decide) (by simpa using h1)) _ ?_, k⟩
  rw [b_jacobi_identity, k, b_antisymmetric f e, map_neg, LinearMap.neg_apply, b_jacobi_identity, h1, h4, two_smul]
  simp
theorem mass_construction {E r A} {e f : Fin r → vec_2 D.n ℂ} {c} (t : principal_element_conditions D.L E A e f c) {i j} (d : i ≠ j) (a : A i j = -1) (a' : A j i = -1) :
    projection_pair_data (B D.L · ·) ![![0, e i, B D.L (e i) (e j)], ![f i, 0, e j], ![B D.L (f j) (f i), f j, 0]] := by
  have algebraic_extension_formally_etale : ∀ i j, i ≠ j → B D.L (f i) (e j) = 0 := fun i j d => by rw [b_antisymmetric, t.eval_shifted j i d.symm, neg_zero]
  have s : ∀ i j, i ≠ j → A j i = -1 → _ := fun i j d a => lie_bracket_eigenvector_identity (t.ad_B_E_L_identity i) (by simpa [t.two] using t.unit_factor_of_two i i) (algebraic_extension_formally_etale i j d) (by simp [t.he, a])
  have s' : ∀ i j, i ≠ j → A j i = -1 → _ := fun i j d a => lie_bracket_eigenvector_identity (e := f i) (f := e i) (y := f j) (by simp [b_antisymmetric (f i) (e i), t.unit_factor_of_two, t.two])
    (by simp [b_antisymmetric (f i) (e i), t.ad_B_E_L_identity]) (t.eval_shifted i j d) (by simp [b_antisymmetric (f i) (e i), t.unit_factor_of_two, a])
  obtain ⟨a1, a2⟩ := s i j d a'
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := s j i d.symm a
  obtain ⟨c1, c2⟩ := s' j i d.symm a
  obtain ⟨d1, d2⟩ := s' i j d a'
  rw [b_antisymmetric (e j) (e i), map_neg, neg_eq_iff_eq_neg] at bound_iterated k_leq_R_bound
  rw [b_antisymmetric (f i) (f j), map_neg, neg_eq_iff_eq_neg] at d1 d2
  have u : B D.L (B D.L (e i) (e j)) (B D.L (f j) (f i)) = B D.L (e i) (f i) + B D.L (e j) (f j) := by
    rw [b_jacobi_identity, b_antisymmetric _ (f j), k_leq_R_bound, b_antisymmetric _ (f i), b_antisymmetric (B D.L _ _) (f i), a2, map_neg, map_neg, map_neg, b_antisymmetric (f j), b_antisymmetric (f i)]; simp
  have v : ∀ k, B D.L (B D.L (e i) (e j)) (B D.L (e k) (f k)) = -(A i k + A j k : ℂ) • B D.L (e i) (e j) ∧
      B D.L (B D.L (f j) (f i)) (B D.L (e k) (f k)) = (A i k + A j k : ℂ) • B D.L (f j) (f i) := fun k => by
    constructor <;> rw [b_antisymmetric, b_jacobi_identity] <;> simp only [t.he, t.unit_factor_of_two, map_smul, LinearMap.smul_apply] <;> module
  have w : ∀ k, B D.L (e k) (B D.L (e k) (f k)) = -(e k + e k) ∧ B D.L (f k) (B D.L (f k) (e k)) = -(f k + f k) := fun k =>
    ⟨by rw [b_antisymmetric, t.ad_B_E_L_identity, two_smul], by rw [b_antisymmetric (f k) (e k), map_neg, ← b_antisymmetric, t.unit_factor_of_two, t.two, neg_smul, Int.cast_ofNat, two_smul]⟩
  intro p q n
  fin_cases p <;> fin_cases q <;> first | exact (n rfl).elim | simp [Fin.forall_fin_succ, w, a1, a2, bound_iterated, k_leq_R_bound, c1, c2, d1, d2, t.eval_shifted _ _ d,
    t.eval_shifted _ _ d.symm, algebraic_extension_formally_etale _ _ d, algebraic_extension_formally_etale _ _ d.symm, b_antisymmetric (B D.L (e i) (e j)) (e _), b_antisymmetric (B D.L (e i) (e j)) (f _), b_antisymmetric (B D.L (f j) (f i)) (e _),
    b_antisymmetric (B D.L (f j) (f i)) (f _), b_antisymmetric (B D.L (f j) (f i)) (B D.L (e i) (e j)), u, v, a, a', t.two]
  all_goals module
theorem invariant_submodule_contains_all_eigenvectors {E r A} {e f : Fin r → vec_2 D.n ℂ} {c} (t : principal_element_conditions D.L E A e f c) (eval_shift_hom : Lie.finite_type_cartan_matrix A) (witt_trunc_lift : ∀ i j, A i j = A j i)
    {U : Submodule ℂ (vec_2 D.n ℂ)} (b : ∀ w ∈ U, ∀ x, B D.L w x ∈ U) {i} (h : e i ∈ U) (k) : e k ∈ U ∧ f k ∈ U := by
  have := (eval_shift_hom.con {k | e k ∈ U} ⟨i, h⟩ fun k p l n => by
    have := b _ (b _ p (f k)) (e l)
    rwa [t.he, U.smul_mem_iff (Int.cast_ne_zero.2 ((witt_trunc_lift l k).trans_ne n))] at this).ge (Set.mem_univ k)
  have a := b _ (b _ this (f k)) (f k)
  rw [t.unit_factor_of_two, U.smul_mem_iff (by simp [t.two])] at a
  exact ⟨this, a⟩
theorem matrix_entry_predicate_preservation {V : Type} (P : V → Prop) {o a b c d e f : V} (_ : P o) (_ : P a) (_ : P b) (_ : P c) (_ : P d) (_ : P e) (_ : P f) (p q) :
    P (![![o, a, b], ![c, o, d], ![e, f, o]] p q) := by fin_cases p <;> fin_cases q <;> assumption
theorem prime_field_solution_existence (h : exists_good_structure_data D) : ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∃ Z, irreducible_triple_structure D (K := ℚ_[r]) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, witt_trunc_lift, r2⟩ := h
  have t := three_way_shifted_sum P
  have h_sym_replace : ∀ i j, A i j = A j i := fun i j => congrFun₂ witt_trunc_lift j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, w_is_grade_zero, p⟩ := P.eval_shift_hom.1.pos
    refine absurd ((P.eval_shift_hom.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, h_sym_replace j i] at this
    have : A i j ≤ -2 := by have := P.eval_shift_hom.1.neg i j d; have := n i j d; omega
    nlinarith [w_is_grade_zero i, w_is_grade_zero j]
  obtain ⟨θ, h_lift_indep, -, lift_component, pl, T, T1, iterated_tower_bounds⟩ := index_to_variable cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : vec_2 D.n ℂ →+ vec_2 D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ vanishing_propagation D.L P.e P.f, ∀ y ∈ vanishing_propagation D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.mapped_G_satisfies_condition F (fun p => n (iterated_tower_bounds _ m _ m' (p θ h_lift_indep lift_component)).symm) a b, s_preserves_b]
  have nat_literal_bound := mass_construction t d a (h_sym_replace j i ▸ a)
  generalize one_point_weighted_sum_probabilistic_independence_bounds : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at nat_literal_bound
  have mZ : ∀ p q, Z p q ∈ vanishing_propagation D.L P.e P.f ∧ monotone_predicate_le E (Z p q) := one_point_weighted_sum_probabilistic_independence_bounds ▸ matrix_entry_predicate_preservation (fun x => x ∈ vanishing_propagation D.L P.e P.f ∧ monotone_predicate_le E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨e_i_in_minimal_lie_sub i, t.spectral_sum_mul_e i⟩ ⟨minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (e_i_in_minimal_lie_sub j), (t.spectral_sum_mul_e i).commutator_x (t.spectral_sum_mul_e j)⟩ ⟨f_i_in_minimal_lie_sub i, t.auxiliary_complex_matrix_G_result i⟩ ⟨e_i_in_minimal_lie_sub j, t.spectral_sum_mul_e j⟩
    ⟨minimal_lie_sub_closed_under_B (f_i_in_minimal_lie_sub j) (f_i_in_minimal_lie_sub i), (t.auxiliary_complex_matrix_G_result j).commutator_x (t.auxiliary_complex_matrix_G_result i)⟩ ⟨f_i_in_minimal_lie_sub j, t.auxiliary_complex_matrix_G_result j⟩
  have := cm.1
  obtain ⟨l, _, l1, ⟨φ⟩⟩ := exists_prime_embedding_into_rationals (K := E)
  suffices H : irreducible_triple_structure D fun p q => Φ (Z p q) from ⟨l, ‹_›, l1, _, (irreducible_triple_structure.teichmuller_downward (K' := ℂ) (Z := fun p q k => ⟨Φ (Z p q) k, by
    rw [hΦ, Finset.sum_apply]; exact sum_mem fun σ _ => (cm.2.2 σ _ ((mZ p q).2 k)).1⟩) H).up φ⟩
  refine ⟨nat_literal_bound.map Φ (P := (· ∈ vanishing_propagation D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨minimal_lie_sub_closed_under_B a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst one_point_weighted_sum_probabilistic_independence_bounds; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [b_antisymmetric]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine invariant_submodule_contains_all_eigenvectors t P.eval_shift_hom.1 h_sym_replace (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, s_preserves_b]; exact id' _ m _
    · rw [← t.ad_B_E_L_identity, Submodule.mem_comap, ← one σ m _ (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)) _ (e_i_in_minimal_lie_sub i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (lie_algebra_galois_descent.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).iterate_R_ge_two cm
  · rw [(t.spectral_sum_mul_e k).congr h]; exact (al σ m k).1
  · rw [(t.spectral_sum_mul_e k).conj h, (t.spectral_sum_mul_e k).swap_flag cm, t.property_embedding_monotone_in_R]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
