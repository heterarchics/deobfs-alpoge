import Proofs.unitary_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix Finset
variable {n m : ℕ} {Z : Type} [CommRing Z] [Algebra ℚ Z] {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)}
  {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)} {S S' : Set (M n ℚ)}
theorem up_injective_centralizer_adjoin_approximation {K : Type} [Field K] [CharZero K] : Function.Injective (up K (n := n)) := Matrix.map_injective (algebraMap ℚ K).injective
theorem phragmen_lindelof_upper_half_plane (φ : Z →ₗ[ℚ] ℚ) (x : M n ℚ) (X : M n Z) : (up Z x * X).map φ = x * X.map φ ∧ (X * up Z x).map φ = X.map φ * x :=
  ⟨Matrix.ext fun u v => by simp only [up_entry_eq_algebraMap, mul_apply, map_apply, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul],
    Matrix.ext fun u v => by simp only [up_entry_eq_algebraMap, mul_apply, map_apply, map_sum, mul_comm (X _ _), ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm (x _ _)]⟩
theorem commuting_matrix_in_span_centralizer {X : M n Z} (h : ∀ s ∈ S, Commute (up Z s) X) : X ∈ Submodule.span Z (up Z '' Subalgebra.centralizer ℚ S) := by
  obtain ⟨p, p1, p2⟩ := existence_of_commuting_projection (Subalgebra.centralizer ℚ S).toSubmodule
  refine (?_ : ∑ i, X i.1 i.2 • up Z (p i) = X) ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, p1 i, rfl⟩)
  refine Matrix.ext fun r s => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (algebraMap ℚ ℂ).injective ?_)
  have := congrFun₂ (p2 _ (Submodule.subset_span ⟨X.map φ, fun x k => (phragmen_lindelof_upper_half_plane φ x X).1.symm.trans
    ((congrArg (Matrix.map · φ) (h x k)).trans (phragmen_lindelof_upper_half_plane φ x X).2), rfl⟩)) r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, up_entry_eq_algebraMap, smul_eq_mul, map_apply, mul_comm (X _ _), ← Algebra.smul_def, map_sub,
    map_sum, map_smul, map_zero, sub_eq_zero, mul_comm (p _ _ _), map_mul] at this ⊢
  exact this
open scoped MatrixOrder in
theorem q_d_to_value {Q x y : M m ℝ} (h : Q.PosDef) (s : xᵀ * Q = Q * y) : 0 ≤ (y * x).trace ∧ ((y * x).trace = 0 → x = 0) := by
  obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
  have e : ((b.1 * x * b⁻¹.1)ᴴ * (b.1 * x * b⁻¹.1)).trace = (y * x).trace := by
    have : star b⁻¹.1 * star b.1 = 1 := by rw [← star_mul, b.mul_inv, star_one]
    rw [← one_mul (y * x), ← b.inv_mul, mul_assoc _ _ (y * x), trace_mul_comm b⁻¹.1, ← star_eq_conjTranspose, star_mul, star_mul]
    congr 1
    replace s : star x * _ = _ := s
    linear_combination (norm := noncomm_ring) star b⁻¹.1 * s * x * b⁻¹.1 + this * b.1 * y * x * b⁻¹.1
  exact ⟨e ▸ (posSemidef_conjTranspose_mul_self _).trace_nonneg, fun z => by
    simpa only [Units.mul_left_eq_zero, Units.mul_right_eq_zero] using trace_conjTranspose_mul_self_eq_zero_iff.1 (e.trans z)⟩
theorem adjoin_is_integral_submodule {Q : M n ℝ} (h : Q.PosDef) (k : ∀ s ∈ S, ∃ s' ∈ Algebra.adjoin ℝ (up ℝ '' S), (up ℝ s)ᵀ * Q = Q * s') :
    state_type_bounded_approximation_arrays (Algebra.adjoin ℚ S).toSubmodule := fun x p z => by
  obtain ⟨y, u, v⟩ : ∃ s' ∈ Algebra.adjoin ℝ (up ℝ '' S), (up ℝ x)ᵀ * Q = Q * s' := by
    clear z
    induction p using Algebra.adjoin_induction with
    | mem _ p => exact k _ p
    | algebraMap r => exact ⟨(r : ℝ) • 1, Subalgebra.smul_mem _ (one_mem _) _, by
        simp [Algebra.algebraMap_eq_smul_one, Rat.cast_smul_eq_qsmul]⟩
    | add _ _ _ _ u v => exact u.elim fun s u => v.elim fun t v => ⟨_, add_mem u.1 v.1, by
        rw [map_add, transpose_add, add_mul, u.2, v.2, mul_add]⟩
    | mul _ _ _ _ u v => exact u.elim fun s u => v.elim fun t v => ⟨_, mul_mem v.1 u.1, by
        rw [map_mul, transpose_mul, mul_assoc, u.2, ← mul_assoc, v.2, mul_assoc]⟩
  refine up_injective_centralizer_adjoin_approximation (((q_d_to_value h v).2 ?_).trans (map_zero _).symm)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at u
  refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (up ℝ x)))).2 (fun w r => ?_) u
  obtain ⟨w, r', rfl⟩ := (Submonoid.closure_le (S := ((Algebra.adjoin ℚ S).map (up ℝ)).toSubmonoid)).2
    (Set.image_mono Algebra.subset_adjoin) r
  exact (congrArg trace (map_mul (up ℝ) w x)).symm.trans (by rw [up_trace_eq_algebraMap, trace_mul_comm, z w r', map_zero])
theorem multiplicative_map_injective_on_B (f : symplectic_structure ψ a) {R : Type} [Ring R] [Algebra ℚ R] [Nontrivial R] {κ : M n ℚ →ₗ[ℚ] R} (o : κ 1 = 1)
    (k : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y) {x : M n ℚ} (p : x ∈ B a) (z : κ x = 0) : x = 0 := by
  obtain ⟨_, b, b', ν, h, n1, -⟩ := f.nonunit_iff_valuation_lt_one
  have c := fun y x p => h.mapped_G_satisfies_condition (left_right_mul (x := x) p) y
  have : ∑ j, (∑ i, b i * (b j * x) * b' i) * b' j = ∑ j, (∑ i, b i * b j * b' i) * (x * b' j) := by
    simpa [sum_mul] using h.dual_basis_trace_sum_right (LinearMap.mul ℚ _ ∘ₗ ∑ i, LinearMap.mulLeftRight ℚ (b i, b' i)) (left_right_mul p)
  rw [← mul_one x, ← n1, ← mul_assoc, mul_sum, sum_congr rfl fun j _ => by rw [← mul_assoc, (c _ x p).eq, mul_assoc], ← this,
    sum_eq_zero fun j _ => ?_, zero_mul]
  refine mul_eq_zero_of_left (by_contra fun d => ?_) _
  obtain ⟨y, u, v⟩ := f.action_preserves_membership (c _) d
  have := k (c (b j * x) a (Commute.refl a)) (v a (Commute.refl a))
  have m : ∀ i, b i ∈ B a := h.m
  simp [u, o, k (mul_mem (m _) (mul_mem (m _) p)) (h.m' _), k (m _) (mul_mem (m _) p), k (m _) p, z] at this
theorem factorial_divisibility_for_adjoin_elements (le : Algebra.adjoin ℚ S ≤ B a) {x : M n ℚ} (p : x ∈ Algebra.adjoin ℚ S) : ∀ᶠ c : ℕ in Filter.atTop, ∀ (R : Type) [Ring R]
    [Algebra ℚ R] (Λ : Subring R) (κ : M n ℚ →ₗ[ℚ] R) q, κ 1 = 1 → (∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y) →
    c.factorial ∣ q → (∀ s ∈ S, q • κ s ∈ Λ) → q ^ c • κ x ∈ Λ := by
  have monomial_to_poly : ∀ {R : Type} [Ring R] {Λ : Subring R} {y : R} {q q' : ℕ}, q ∣ q' → q • y ∈ Λ → q' • y ∈ Λ := fun ⟨k, e⟩ h => by
    simpa only [e, smul_smul, mul_comm k] using nsmul_mem h k
  induction p using Algebra.adjoin_induction with
  | mem _ p => filter_upwards [Filter.eventually_ne_atTop 0] with c c0 R _ _ Λ κ q _ _ _ h using monomial_to_poly (dvd_pow_self q c0) (h _ p)
  | algebraMap r =>
    filter_upwards [Filter.eventually_ge_atTop r.den] with c c0 R _ _ Λ κ q o _ d _
    refine monomial_to_poly (((Nat.dvd_factorial r.den_pos c0).trans d).pow (r.den_pos.trans_le c0).ne') ?_
    rw [Algebra.algebraMap_eq_smul_one, map_smul, o, ← smul_assoc, nsmul_eq_mul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact zsmul_mem (one_mem Λ) _
  | add _ _ _ _ u v =>
    filter_upwards [u, v] with c u v R _ _ Λ κ q o k d h
    simpa only [map_add, smul_add] using add_mem (u R Λ κ q o k d h) (v R Λ κ q o k d h)
  | mul _ _ p r u v =>
    obtain ⟨c, u, v⟩ := (u.and v).exists
    filter_upwards [Filter.eventually_ge_atTop (c + c)] with c' l R _ _ Λ κ q o k d h
    replace d := (Nat.factorial_dvd_factorial (le_self_add.trans l)).trans d
    exact monomial_to_poly (pow_dvd_pow q l) (by
      simpa only [k (le p) (le r), smul_mul_smul_comm, pow_add] using mul_mem (u R Λ κ q o k d h) (v R Λ κ q o k d h))
theorem involution_module_closure {ψ : M m ℚ} (h : is_symplectic_form ψ) {α z y : M m ℝ} (s : digit_weighted_with_piecewise_gamma ψ α = -α) (p : z ∈ Algebra.adjoin ℝ {α}) {W : Submodule ℝ (M m ℝ)}
    (k : ∀ y ∈ W, α * α * y ∈ W) (u : y ∈ W) : (z + digit_weighted_with_piecewise_gamma ψ z) * y ∈ W := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℝ α ▸ p
  have d : ∀ i, digit_weighted_with_piecewise_gamma ψ (α ^ i) = (-α) ^ i ∧ (α * α) ^ i * y ∈ W := fun i => by
    induction i with
    | zero => exact ⟨by simp [h.one_2], by simpa using u⟩
    | succ i v => exact ⟨by rw [pow_succ, h.mul, s, v.1, pow_succ'], by rw [pow_succ', mul_assoc]; exact k _ v.2⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range, map_sum, map_smul, ← sum_add_distrib, ← smul_add,
    sum_mul, smul_mul_assoc, d]
  refine sum_mem fun i _ => W.smul_mem _ ?_
  rcases i.even_or_odd with v | v
  · obtain ⟨j, rfl⟩ := v.two_dvd
    simpa only [v.neg_pow, pow_mul, sq, add_mul, neg_mul_neg] using add_mem (d j).2 (d j).2
  simp [v.neg_pow]
abbrev Λ (m : ℕ) : Subring (M m ℝ) := (Int.castRingHom ℝ).mapMatrix.range
theorem lam {x : M m ℝ} (h : x ∈ Λ m) : IsIntegral ℤ x ∧ (∃ t : ℤ, x.trace = t) ∧ xᵀ ∈ Λ m ∧ ∃ y, up ℝ y = x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨(IsIntegral.of_finite ℤ y).map (Algebra.ofId ℤ ℝ).mapMatrix, ⟨y.trace, by simp [trace]⟩, ⟨yᵀ, rfl⟩,
    y.map Int.cast, Matrix.ext fun _ _ => Rat.cast_intCast _⟩
def real_span_of_B (α : M m ℝ) : Subalgebra ℝ (M m ℝ) := (Subalgebra.centralizer ℝ {α}).copy {x | Commute α x} (Set.ext fun x => by
  simp [Set.mem_centralizer_iff, Commute, SemiconjBy])
@[reducible] def star_ring_on_centralizer {ψ : M m ℚ} (h : is_symplectic_form ψ) {α : M m ℝ} (s : digit_weighted_with_piecewise_gamma ψ α = -α) : StarRing (real_span_of_B α) where
  star x := ⟨digit_weighted_with_piecewise_gamma ψ x.1, h.mapped_G_satisfies_condition s x.2⟩
  star_involutive _ := Subtype.ext (h.indicator_vec _)
  star_mul _ _ := Subtype.ext (h.mul _ _)
  star_add _ _ := Subtype.ext (map_add _ _ _)
def analytic_path_structure (ψ : M m ℚ) (J : M m ℝ) : Prop := ∀ x, Commute J x → 0 ≤ (digit_weighted_with_piecewise_gamma ψ x * x).trace ∧ ((digit_weighted_with_piecewise_gamma ψ x * x).trace = 0 → x = 0)
theorem equiv_fixed_point_identity {ψ : M m ℚ} (h : is_symplectic_form ψ) {J k k' u : M m ℝ} (p : analytic_path_structure ψ J) (c : Commute J k) (c' : Commute J k') {N : ℕ}
    (e : (digit_weighted_with_piecewise_gamma ψ k' * k').trace = (digit_weighted_with_piecewise_gamma ψ k * k).trace) (d : digit_weighted_with_piecewise_gamma ψ k * k - digit_weighted_with_piecewise_gamma ψ k * k' = N • u) (v : u ∈ Λ m)
    (l : 2 * (digit_weighted_with_piecewise_gamma ψ k * k).trace < N) : k = k' := by
  letI := star_ring_on_centralizer h (α := 0) (by simp)
  obtain ⟨t, ht⟩ := (lam v).2.1
  exact congrArg Subtype.val (fixing_group (E := (real_span_of_B J).toSubring.toAddSubgroup.comap (real_span_of_B 0).val.toAddMonoidHom)
    (tr := (traceLinearMap _ ℝ ℝ ∘ₗ (real_span_of_B 0).val.toLinearMap).restrictScalars ℚ) (fun x => h.transpose_2 _)
    (fun x r => (p x r).imp_right fun k z => Subtype.ext (k z)) (w := fun _ : Unit => 1) (k := fun _ => ⟨k, .zero_left _⟩)
    (k' := fun _ => ⟨k', .zero_left _⟩) (fun _ => ⟨one_pos, c, c', e⟩) (N := N) (t := t)
    (by simpa only [univ_unique, sum_singleton, one_smul, trace_sub, trace_smul, ht, ← nsmul_eq_mul] using! congrArg trace d)
    (by simpa only [univ_unique, sum_singleton, one_smul] using! l) ())
variable (ψ a S S') in
structure algebraic_structure_data_centralizer_adjoin_approximation (ψ' a' : M m ℚ) (κ : M n ℚ →ₗ[ℚ] M m ℚ) (P : M m ℝ) (q : ℕ) : Prop where
  sk : is_symplectic_form ψ' ∧ digit_weighted_with_piecewise_gamma ψ' a' = -a' ∧ a' ≠ 0
  one : κ 1 = 1
  mul : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y
  st : ∀ {x}, x ∈ B a → κ (digit_weighted_with_piecewise_gamma ψ x) = digit_weighted_with_piecewise_gamma ψ' (κ x)
  action_preserves_C : ∀ x, Commute a' (κ x)
  surjectivity_alpha : ∀ x, Commute (up ℝ a') x → (∀ y ∈ B a, Commute (P * up ℝ (κ y) * digit_weighted_with_piecewise_gamma ψ' P) x) → x ∈ Algebra.adjoin ℝ {up ℝ a'}
  pair_action_identity : ∀ x, up ℝ x ∈ Algebra.adjoin ℝ {up ℝ a'} → x ≠ 0 → IsUnit x
  u : digit_weighted_with_piecewise_gamma ψ' P * P = 1 ∧ Commute (up ℝ a') P
  den : 0 < q ∧ m ≤ q ∧ (∀ x ∈ Λ m, q • digit_weighted_with_piecewise_gamma ψ' x ∈ Λ m) ∧ (∀ s ∈ S, q • up ℝ (κ s) ∈ Λ m) ∧ ∀ s ∈ S', q • (P * up ℝ (κ s) * digit_weighted_with_piecewise_gamma ψ' P) ∈ Λ m
theorem main_existence_theorem_centralizer_adjoin_approximation_2 (f : descent_data_centralizer_adjoin_approximation ψ a e (Algebra.adjoin ℚ S') C U Ψ) (hS : B a = Algebra.adjoin ℚ S) : ∃ c : ℕ, 0 < c ∧ ∀ m ψ' a' κ (P : M m ℝ) q (θ : M n ℚ → _),
    algebraic_structure_data_centralizer_adjoin_approximation ψ a S S' ψ' a' κ P q → c.factorial ∣ q → (∀ x, P * up ℝ (κ x) * digit_weighted_with_piecewise_gamma ψ' P = θ x) → q ^ c • θ e ∈ Λ m ∧ ∀ (N : ℕ) J g u, analytic_path_structure ψ' J →
    Commute (up ℝ a') J → 0 < N → g = 1 + ((q ^ c) ^ 8 * N) • u → u ∈ Λ m → Commute (up ℝ a') u → digit_weighted_with_piecewise_gamma ψ' g * g = 1 → g * (1 - θ e) = 1 - θ e →
    (∀ c ∈ C, e * c * e = c → Commute J (θ c) ∧ Commute J (digit_weighted_with_piecewise_gamma ψ' g * θ c * g)) → ∃ G, ∃ v ∈ Λ m, G = 1 + N • v ∧ digit_weighted_with_piecewise_gamma ψ' G * G = 1 ∧
      Commute (up ℝ a') G ∧ G * θ e = g * θ e ∧ (∀ c ∈ C, Commute (θ c) G) ∧ ∀ j (W : Submodule ℝ (M m ℝ)),
        (∀ y ∈ W, up ℝ a' * up ℝ a' * y ∈ W) → (∀ y ∈ U j, θ y ∈ W) → ∀ x ∈ U j, G * θ x * digit_weighted_with_piecewise_gamma ψ' G ∈ W := by
  obtain ⟨T, T', c₀, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, c0, h⟩ := index_type_constructor f
  choose tb product_valuation_bound_relation_valuation_construction using fun x : M n ℚ => trace_scaling_relation x.charpoly_monic.ne_zero
  obtain ⟨c, ⟨c1, c2⟩, d1, d2, d3⟩ := (((Filter.eventually_ge_atTop c₀).and (Filter.eventually_ge_atTop 2)).and
    (((Filter.eventually_all_finite t1).2 fun x p => (factorial_divisibility_for_adjoin_elements hS.ge (hS.le (sum_bounded_by_next_growth p))).and (Filter.eventually_ge_atTop (tb x))).and
    (((Filter.eventually_all_finite t2).2 fun x p => factorial_divisibility_for_adjoin_elements f.le.1 (opaque_implication_3 p)).and
    (factorial_divisibility_for_adjoin_elements f.le.1 (centralizer_is_subalgebra f.nd fun y p => (f.mapped_G_satisfies_condition y p).2))))).exists
  refine ⟨c, two_pos.trans_le c2, fun m ψ' a' κ P q θ k dvd_map hθ => ?_⟩
  obtain rfl := funext hθ
  obtain ⟨sk, s, a0⟩ := k.sk
  obtain ⟨q0, map_int_poly_to_rat, e1, e2, g_inverse_lipschitz⟩ := k.den
  replace s : digit_weighted_with_piecewise_gamma ψ' (up ℝ a') = -up ℝ a' := by rw [twisted_transpose_commutes_with_rational_up, s, map_neg]
  letI := star_ring_on_centralizer sk s
  have i := mul_eq_one_comm.1 k.u.1
  haveI : Nontrivial (real_span_of_B (up ℝ a')) := ⟨⟨⟨_, Commute.refl _⟩, 0, fun z => a0 (up_injective_centralizer_adjoin_approximation ((congrArg Subtype.val z).trans (map_zero _).symm))⟩⟩
  let V := (real_span_of_B (up ℝ a')).val
  obtain ⟨θ, hθ⟩ : ∃ θ : M n ℚ →ₗ[ℚ] real_span_of_B (up ℝ a'), ∀ x, (θ x).1 = P * up ℝ (κ x) * digit_weighted_with_piecewise_gamma ψ' P := ⟨⟨⟨fun x => ⟨_, (k.u.2.mul_right
    ((k.action_preserves_C x).map (up ℝ))).mul_right (sk.mapped_G_satisfies_condition s k.u.2)⟩, fun _ _ => Subtype.ext (by simp [mul_add, add_mul])⟩,
    fun _ _ => Subtype.ext (by simp)⟩, fun _ => rfl⟩
  have zc : ∀ x : real_span_of_B (up ℝ a'), (∀ y ∈ B a, Commute (θ y) x) → x.1 ∈ Algebra.adjoin ℝ {up ℝ a'} := fun x r =>
    k.surjectivity_alpha _ x.2 fun y p => hθ y ▸ (r y p).map V
  have hk : multiplier_structure ψ a θ := ⟨Subtype.ext (by rw [hθ, k.one, map_one, mul_one, i]; rfl), fun p r => Subtype.ext (by
      simp only [Subalgebra.coe_mul, hθ, k.mul p r, map_mul, mul_assoc, ← mul_assoc _ P, k.u.1, one_mul]),
    fun p => Subtype.ext (show _ = digit_weighted_with_piecewise_gamma ψ' _ by simp only [hθ, sk.mul, sk.indicator_vec, k.st p, twisted_transpose_commutes_with_rational_up, mul_assoc]), fun x r y =>
      Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute (zc x r) (Commute.symm y.2))⟩
  let matrix_conjugate : M m ℝ →+* M m ℝ := ⟨⟨⟨fun x => digit_weighted_with_piecewise_gamma ψ' P * x * P, by rw [mul_one, k.u.1]⟩, fun x y => by
    simp only [mul_assoc, ← mul_assoc P, i, one_mul]⟩, by simp, fun x y => by simp only [mul_add, add_mul]⟩
  have cc : ∀ x, matrix_conjugate (P * x * digit_weighted_with_piecewise_gamma ψ' P) = x := fun x => show digit_weighted_with_piecewise_gamma ψ' P * _ * P = _ by
    simp only [mul_assoc, k.u.1, mul_one]; rw [← mul_assoc, k.u.1, one_mul]
  have eventually_property_c_at_top : ∀ s ∈ S', q • θ s ∈ (Λ m).comap V.toRingHom := fun s p => show q • (θ s).1 ∈ Λ m from hθ s ▸ g_inverse_lipschitz s p
  simp only [← hθ]
  refine ⟨d3 _ _ θ q hk.one hk.mul dvd_map eventually_property_c_at_top, fun N J g u embed_to_r_vector lift_to_q_module_via_pi triangular_action_conditions eg h_valuation_bound_12 property_N g1 g2 eta2_over_eta3_cubed => ?_⟩
  have component_x : Commute (up ℝ a') g := eg ▸ (Commute.one_right _).add_right (property_N.smul_right _)
  obtain ⟨G, v, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h (real_span_of_B (up ℝ a')) θ (q ^ c) ((Λ m).comap (matrix_conjugate.comp V.toRingHom)) ((Λ m).comap V.toRingHom)
    ((real_span_of_B J).toSubring.toAddSubgroup.comap V.toAddMonoidHom) ((traceLinearMap _ ℝ ℝ ∘ₗ V.toLinearMap).restrictScalars ℚ) hk
    ⟨⟨⟨P, k.u.2⟩, star ⟨P, k.u.2⟩, Subtype.ext k.u.1, Subtype.ext i, fun x => (congrArg (· ∈ Λ m) (cc x.1)).to_iff.symm⟩, fun x p => ⟨by
      simpa only [smul_smul, ← pow_succ, Nat.sub_add_cancel (one_le_two.trans c2)] using! nsmul_mem (e1 _ p) (q ^ (c - 1)),
      (isIntegral_algHom_iff V.toRingHom.toIntAlgHom Subtype.val_injective).1 (lam p).1, (lam p).2.1⟩, fun x y => trace_mul_comm x.1 y.1,
      fun _ => sk.transpose_2 _, fun x r => (embed_to_r_vector x r).imp_right fun k z => Subtype.ext (k z), fun x r => ⟨(r ⟨J, lift_to_q_module_via_pi⟩).map V, fun p z => by
        obtain ⟨y, hy⟩ := (lam p).2.2.2
        obtain ⟨w, hw⟩ := (k.pair_action_identity y (hy ▸ zc x fun _ _ => r _) fun d => z (Subtype.ext (hy.symm.trans (by rw [d, map_zero]; rfl)))).map (up ℝ)
        replace hw : w.1 = x.1 := hw.trans hy
        exact ⟨⟨x, ⟨w⁻¹.1, Commute.units_inv_right (hw ▸ x.2)⟩, Subtype.ext (hw ▸ w.mul_inv :), Subtype.ext (hw ▸ w.inv_mul :)⟩, rfl⟩⟩⟩
    (pow_pos q0 c) (((Nat.dvd_factorial c0 c1).trans dvd_map).pow (by omega)) (fun x p => ⟨(d1 x p).1 _ _ θ q hk.one hk.mul dvd_map fun s r =>
      show matrix_conjugate (q • (θ s).1) ∈ Λ m by rw [map_nsmul, hθ, cc]; exact e2 s r, show (θ x).1.trace ≤ _ by
        rw [hθ, trace_mul_cycle, k.u.1, one_mul, up_trace_eq_algebraMap]
        have := product_valuation_bound_relation_valuation_construction x m (κ x) ((Polynomial.aeval_algHom_apply (AlgHom.ofLinearMap (κ ∘ₗ (B a).val.toLinearMap) k.one fun x y =>
          k.mul x.2 y.2) ⟨x, sum_bounded_by_next_growth p⟩ _).trans ((congrArg κ ((Polynomial.aeval_algHom_apply (B a).val _ _).symm.trans
            (aeval_self_charpoly x))).trans (map_zero κ)))
        have l : m * tb x ≤ q ^ c := (Nat.mul_le_mul map_int_poly_to_rat (((d1 x p).2.trans c.self_le_factorial).trans (Nat.le_of_dvd q0 dvd_map))).trans
          ((sq q).ge.trans (Nat.pow_le_pow_right q0 c2))
        exact (Rat.cast_le.2 this).trans (by exact_mod_cast l)⟩) (fun x p => d2 x p _ _ θ q hk.one hk.mul dvd_map eventually_property_c_at_top) N ⟨g, component_x⟩ ⟨u, property_N⟩ triangular_action_conditions
    (Subtype.ext eg) h_valuation_bound_12 (Subtype.ext g1) (Subtype.ext (mul_eq_one_comm.1 g1)) (Subtype.ext g2) eta2_over_eta3_cubed
  exact ⟨G, v, h1, congrArg V h2, congrArg V h3, G.2, congrArg V h4, fun c p => (h5 c p).map V, fun j W p r =>
    reduction_coordinate_height_dichotomy j ((W.comap V.toLinearMap).restrictScalars ℚ) fun z w y t => involution_module_closure sk s (zc z fun _ _ => w _) p (r y t)⟩

end almost_complex_lattice_automorphic.centralizer_adjoin_approximation
