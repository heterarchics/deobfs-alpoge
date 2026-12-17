import Proofs.lattice_projection_isometry

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

theorem closed_subgroup_no_lines_compact_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : AddSubgroup E} (closed : IsClosed (H : Set E)) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) {K : Set E}
    (hK : IsCompact K) : (H ∩ K : Set E).Finite := by
  by_contra infinite
  obtain ⟨x₀, -, acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact infinite hK Set.inter_subset_right
  have mem : x₀ ∈ (H : Set E) := by
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.mp acc U hU
    exact ⟨y, hy.1, hy.2.1⟩
  have small (k : ℕ) : ∃ y ∈ H, y ≠ 0 ∧ ‖y‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨y, hy, ne⟩ :=
      accPt_iff_nhds.mp acc _ (Metric.ball_mem_nhds x₀ (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨y - x₀, H.sub_mem hy.2.1 mem, sub_ne_zero.mpr ne, by simpa [dist_eq_norm] using hy.1⟩
  choose x xH x0 xlt using small
  have pos (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (x0 k)
  have sphere (k : ℕ) : ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, (pos k).ne']
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨v, boolean_component_weight, φ, hφ, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq sphere
  have norm_tendsto_zero : Filter.Tendsto (fun k => ‖x (φ k)‖) Filter.atTop (nhds 0) :=
    (squeeze_zero (fun k => (pos k).le) (fun k => (xlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have zero : v = 0 := by
    refine line v fun t => ?_
    have lambda_element_in_generated_ring :
      Filter.Tendsto (fun k => (⌊t / ‖x (φ k)‖⌋ : ℝ) * ‖x (φ k)‖) Filter.atTop (nhds t) := by
      have lower : Filter.Tendsto (fun k => t - ‖x (φ k)‖) Filter.atTop (nhds t) := by
        simpa using norm_tendsto_zero.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun k =>
        ?_) fun k => ?_
      · have h := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (t / ‖x (φ k)‖)).le
          (pos (φ k)).le
        rwa [sub_mul, div_mul_cancel₀ _ (pos _).ne', one_mul] at h
      · have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖x (φ k)‖)) (pos (φ k)).le
        rwa [div_mul_cancel₀ _ (pos _).ne'] at h
    refine closed.mem_of_tendsto (lambda_element_in_generated_ring.smul lim) (Filter.Eventually.of_forall fun k => ?_)
    have h := H.zsmul_mem (xH (φ k)) ⌊t / ‖x (φ k)‖⌋
    rw [← Int.cast_smul_eq_zsmul ℝ] at h
    simpa [smul_smul, mul_assoc, (pos _).ne'] using h
  simp [zero] at boolean_component_weight

theorem relative_index_nonzero_matrix_quadratic_forms_3 {g n : ℕ} (n₀ : n ≠ 0) {H Λ : AddSubgroup (phase_space_pair (Fin g))}
    (closed : IsClosed (H : Set (phase_space_pair (Fin g)))) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) (le : Λ ≤ H)
    (lattice : ∀ l, n • cast_integer_to_real_pair l ∈ Λ) : Λ.relIndex H ≠ 0 := by
  have norm_self_positive : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n₀)
  have := (closed_subgroup_no_lines_compact_finite closed line (isCompact_closedBall
    (0 : phase_space_pair (Fin g)) n)).to_subtype
  have bound (a : ℝ) : |a - n * (⌊a / n⌋ : ℝ)| ≤ n := by
    have h₁ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (a / n)).le norm_self_positive.le
    have h₂ := mul_le_mul_of_nonneg_right (Int.floor_le (a / n)) norm_self_positive.le
    rw [sub_mul, div_mul_cancel₀ _ norm_self_positive.ne', one_mul] at h₁
    rw [div_mul_cancel₀ _ norm_self_positive.ne'] at h₂
    rw [abs_le]
    constructor <;> linarith
  have : Finite (H ⧸ Λ.addSubgroupOf H) := by
    refine Finite.of_surjective
      (fun k : ((H : Set (phase_space_pair (Fin g))) ∩ Metric.closedBall 0 n : Set _) =>
        (QuotientAddGroup.mk (⟨k.1, k.2.1⟩ : H) : H ⧸ Λ.addSubgroupOf H)) fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let l : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => ⌊x.1.1 i / n⌋, fun i => ⌊x.1.2 i / n⌋)
    refine ⟨⟨x.1 - n • cast_integer_to_real_pair l, H.sub_mem x.2 (le (lattice l)), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg norm_self_positive.le).mpr fun i => ?_,
        (pi_norm_le_iff_of_nonneg norm_self_positive.le).mpr fun i => ?_⟩
      · simpa [cast_integer_to_real_pair, l] using bound (x.1.1 i)
      · simpa [cast_integer_to_real_pair, l] using bound (x.1.2 i)
    · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      simpa using lattice l
  exact AddSubgroup.index_ne_zero_of_finite

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)} {T : phase_space_pair (Fin c) →ₗ[ℝ] phase_space_pair
    (Fin g)} {Λ : AddSubgroup (phase_space_pair (Fin g))}

private theorem linear_independence_from_separated_points {ι : Type} (y : ι → phase_space_pair (Fin g))
    (hy : ∀ i j, y i - y j ∈ dual_lattice Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities (y i) l.toAdd.1)
      map_one' := by simp [symplectic_form_gaussian_sum_identities, complex_exponential_factor]
      map_mul' := fun l l' => by simp [bilinear_add_right_gaussian_sum_identities, mul_add, is_additive_to_multiplicative] }
  suffices inj :
    Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl =>
    unit_character_implies_integer (r := symplectic_form_gaussian_sum_identities (y i - y j) l) ?_
  have e' : complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities (y i) l) = complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e
      (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * symplectic_form_gaussian_sum_identities (y i - y j) l : ℝ) : ℂ) + 2 * symplectic_form_gaussian_sum_identities
    (y j) l = 2 * symplectic_form_gaussian_sum_identities (y i) l := by
    rw [sub_eq_add_neg, bilinear_add_left_gaussian_sum_identities, bilinear_neg_left]
    push_cast
    ring
  exact mul_right_cancel₀ (complex_exp_never_zero _) ((is_additive_to_multiplicative _ _).symm.trans
    ((congrArg complex_exponential_factor sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def scaled_basis_homomorphism (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ phase_space_pair (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • cast_integer_to_real_pair l) fun l l' => by rw [lattice_map_additive_gaussian_sum_identities, smul_add]

private theorem nsmul_range_index_eq_delta_pow (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem full_lattice_contains_dual (le : Λ ≤ integer_span_subgroup g) :
    integer_span_subgroup g ≤ dual_lattice Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, bilinear_on_lattice_components l l'⟩

private theorem index_product_formula (δ₀ : δ ≠ 0) (le : Λ ≤ integer_span_subgroup g)
    (exponent : ∀ l, δ • cast_integer_to_real_pair l ∈ Λ) :
    (integer_span_subgroup g).relIndex (dual_lattice Λ) * ((dual_lattice Λ).comap (scaled_basis_homomorphism g δ)).index =
      δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : dual_lattice Λ ≤ (scaled_basis_homomorphism g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ :=
      integral_pairing_implies_lattice_membership_matrix_quadratic_forms_3 (x := (δ : ℝ) • y) fun l =>
      (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [bilinear_smul_right, ← bilinear_smul_left, bilinear_antisymmetric,
        Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (integer_span_subgroup g).comap (scaled_basis_homomorphism g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, cast_integer_to_real_pair, Prod.ext_iff,
      funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← nsmul_range_index_eq_delta_pow, ← h₂,
    ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (full_lattice_contains_dual le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem cardinality_bound_for_independent_functions (h : valid_kahler_potential Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0)
    (le : Λ ≤ integer_span_subgroup g)
    (exponent : ∀ l, δ • cast_integer_to_real_pair l ∈ Λ) {α : Type} [Fintype α] {F : α → phase_space_pair (Fin g) →
      ℂ} (gaussians_is_gaussian : ∀ i, oscillatory_integrand_class Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, gauss_kernel_twist q ((N : ℝ) • l) (F i) = F i)
      (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (integer_span_subgroup g).relIndex (dual_lattice Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := index_product_formula δ₀ le exponent
  set D := (dual_lattice Λ).comap (scaled_basis_homomorphism g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → phase_space_pair (Fin g) := fun x => scaled_basis_homomorphism g δ x.out
  let G : (_ ⧸ D) × α → phase_space_pair (Fin g) → ℂ :=
    fun p => gauss_kernel_twist q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have galois_action_on_resolvent_eigenvalue : ∀ p, ∀ l ∈ Λ, gauss_kernel_twist q ((N : ℝ) • l) (G p) = complex_exponential_factor
    (2 * symplectic_form_gaussian_sum_identities (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [gaussian_integral_composition, gaussian_integral_composition, smul_smul, ← is_additive_to_multiplicative,
      add_comm ((N : ℝ) • l), bilinear_antisymmetric ((N : ℝ) • l), bilinear_smul_left,
      bilinear_smul_right]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, periodic_function_structure (N * δ) Ω q (G p) := fun p => ⟨(gaussians_is_gaussian p.2).gauss_kernel_twist h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, galois_action_on_resolvent_eigenvalue p _ (exponent l),
      ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • cast_integer_to_real_pair p.1.out from rfl, bilinear_smul_left,
        bilinear_smul_right, inv_mul_cancel_left₀ δ₁,
      bilinear_on_lattice_components, Complex.ofReal_intCast, complex_exp_even_integer,
        one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := linear_independence_from_separated_points (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 :=
      fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (complex_exponential_factor (q * symplectic_form_gaussian_sum_identities ((N : ℝ) • l.1) a) * ·)
        (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, complex_exponential_factor (q * symplectic_form_gaussian_sum_identities ((N : ℝ) • l.1) a) * G p
        (a + (N : ℝ) • l.1) = complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities (y p.1) l) * G p a :=
        fun p => congrFun (galois_action_on_resolvent_eigenvalue p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm (complex_exponential_factor _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc,
        mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, gauss_kernel_twist, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (complex_exp_never_zero _)
  have count := periodic_function_structure.plus_two_bounded_by_l h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin,
    mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem relative_index_squared_bound (δ₀ : δ ≠ 0) (le : Λ ≤ integer_span_subgroup g) (exponent : ∀ l,
    δ • cast_integer_to_real_pair l ∈ Λ) :
    (integer_span_subgroup g).relIndex (dual_lattice Λ) ≠ 0 ∧
      (integer_span_subgroup g).relIndex (dual_lattice Λ) ^ 2 ≤ Λ.relIndex (dual_lattice Λ) := by
  have h₁ := left_ne_zero_of_mul ((index_product_formula δ₀ le exponent).trans_ne
    (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (integer_span_subgroup g) ≠ 0 := by
    rw [integer_span_subgroup, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((nsmul_range_index_eq_delta_pow g δ).trans_ne (pow_ne_zero _ δ₀))
      (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (full_lattice_contains_dual le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := integer_span_subgroup g
  have χ := linear_independence_from_separated_points (Λ := L) (fun x : dual_lattice Λ ⧸ L.addSubgroupOf _ =>
    x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := integral_pairing_implies_lattice_membership_matrix_quadratic_forms_3 fun l => (e _ ⟨l, rfl⟩).elim fun n e =>
      ⟨-n, by
      rw [bilinear_antisymmetric, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : dual_lattice Λ ⧸ L.addSubgroupOf _)
    (z : L ⧸ Λ.addSubgroupOf L) =>
      complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine periodic_mod_two n ?_
    rw [hm, AddSubgroup.coe_add, bilinear_add_right_gaussian_sum_identities,
      show symplectic_form_gaussian_sum_identities x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex,
    AddSubgroup.index]
    using indep.fintype_card_le_finrank

end matrix_quadratic_forms

end
