import Proofs.block_matrix_adjugate

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix data_bundle_almost_complex_lattice_automorphic
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat is_clearable_by_scaling)
theorem conjugate_rewrite_identity {G : Type} [Group G] {t x : G} (c : Commute x t) (g A B : G) :
    B * (((t * g)⁻¹ * (A * B))⁻¹ * (g⁻¹ * x * g) * ((t * g)⁻¹ * (A * B))) * B⁻¹ = A⁻¹ * x * A := by
  conv_rhs => rw [← c.symm.mul_inv_cancel]
  group
theorem conjugate_product_simplify {G : Type} [Group G] {t x : G} (c : Commute x t) (g s y : G) :
    g⁻¹ * (s * x) * g * (g⁻¹ * (t * y) * g) = g⁻¹ * (s * t * (x * y)) * g := by
  rw [mul_assoc s t, ← mul_assoc t, ← c.eq]; group
theorem encard_injection_bound {ι β : Type} {A : Set ι} {S : Set β} (R : ι → β → Prop) (h : ∀ i ∈ A, ∃ η ∈ S, R i η)
    (u : ∀ i ∈ A, ∀ j ∈ A, ∀ η, R i η → R j η → i = j) : A.encard ≤ S.encard := by
  choose f a b using h
  exact Function.Embedding.encard_le ⟨fun i => ⟨f i i.2, a _ _⟩, fun i j e => Subtype.ext (u _ i.2 _ j.2 _ (b _ _) 
    ((show f i i.2 = f j j.2 from congrArg Subtype.val e) ▸ b j j.2))⟩
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [hp : Fact p.Prime] (e : p_adic_data_structure D C p)
def definable_by_bounded_degree_polynomials (γ θ η : U D.n p) : Prop := η.1 ∈ e.good_p_adic_elements ∧ Commute η γ ∧ Commute η θ
structure quaternion_structure (P : triplet_structure e) (γ θ g : U D.n p) (N N₁ : ℕ) : Prop where
  bs : ∃ b, cartan_matrix_condition P b γ.1
  coefficient_true_branch : θ.1 ∈ transfer_structure_congruence D p ∧ approximable_by_witness P (P.mul_preservation θ.1) ∧ Commute γ θ
  hg : parabolic_automorphism_structure D.L g.1 ∧ dual_basis_pair_for_submodule N₁ g ∧ (∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * γ * g).1) ∧ dual_basis_pair_for_submodule N (g⁻¹ * θ * g)
def differential_matrix_data (c : ℕ) : Prop := ∀ P γ θ g N N₁ (T : Subgroup (U D.n p)), quaternion_structure e P γ θ g N N₁ →
  (∀ t ∈ T, parabolic_automorphism_structure D.L t.1 ∧ dual_basis_pair_for_submodule N₁ t ∧ ∀ η, η = θ ∨ definable_by_bounded_degree_polynomials e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
theorem order_three_implies_order_one {k : U D.n p} (h : k.1 ∈ unit_approximation_set D p 3) : dual_basis_pair_for_submodule 1 k := unit_norm_condition_at_one_iff.2 fun q => coe_units_inv k ▸ modular_set_implies_condition h q
omit hp in
theorem finsupp_of_tuple (grp : ring_structure_axiom) (red : self_referential_property) (rat : cross_domain_galois_bound) (adic_cover_finite_subcover : commutator_conjugation_property) (main_composition_theorem_block_matrix_adjugate_and_integrality : dense_matrix_existence) (gen : rational_approximation_property_p_adic_valuation_galois_2) : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e c => differential_matrix_data e c := fun D C g₀ ite_choice => by
  obtain ⟨N₀, 𝒮, n0, gen⟩ := gen D
  obtain ⟨c1, -, grp⟩ := grp D C g₀ ite_choice
  obtain ⟨c2, -, red⟩ := red D C g₀ ite_choice
  obtain ⟨abs_le_one_cases, -, rat⟩ := rat D C g₀ ite_choice
  obtain ⟨main_result_step_three, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover (N₀ * 1 * N₀) D C g₀ ite_choice
  obtain ⟨linear_bound_coefficient, -, main_composition_theorem_block_matrix_adjugate_and_integrality⟩ := main_composition_theorem_block_matrix_adjugate_and_integrality D C g₀ ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + 2 * main_result_step_three + linear_bound_coefficient + 𝒮.card + 3 * N₀ ^ 4 + 3 * N₀ ^ 2 + 3, by omega,
    fun p hp e eg hc P γ θ g N N₁ T ⟨⟨b, bs⟩, coefficient_true_branch, hg⟩ hT ι s t ht l => by_contra fun no => ?_⟩
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp p e eg (by omega)
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => ((red p e eg (by omega)).2.1 P Q).2
  have d_composed := conjugate_satisfies_predicate_block_matrix_adjugate_and_integrality hp.out hg.2.1 (order_three_implies_order_one bs.2.2.2.1) hg.2.2.1
  have gamma_is_integer_matrix : definable_by_bounded_degree_polynomials e γ θ γ := ⟨approximation_subgroup_membership_from_level3 bs.2.2.2.1, .refl _, coefficient_true_branch.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | definable_by_bounded_degree_polynomials e γ θ η ∧ approximable_by_witness P (P.mul_preservation η.1) ∧ ∃ t ∈ T, dual_basis_pair_for_submodule 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (mul_p_adic_valuation_galois_2_5 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').of_exists_and_bound (conjugate_product_simplify ((hT _ c').2.2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (one_p_adic_valuation_galois_2_2 (P := P)).symm ▸ (r2 _ _ coefficient_true_branch.2.1).2.1 _ (.inl (r2 _ _ coefficient_true_branch.2.1).1), 1, T.one_mem,
        (d_composed.pow 0).of_exists_and_bound (by group)⟩ }
  have hS := main_composition_theorem_block_matrix_adjugate_and_integrality p e eg (by omega) P b γ (S.map (Units.coeHom _)) (N₁ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).2.1.action_preserves_membership.mul ((hg.2.1.mul d).mul hg.2.1.action_preserves_membership)).of_exists_and_bound (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have : ∀ i ∈ s, ∃ B ∈ 𝒮, ∃ A : U D.n p, A.1 ∈ transfer_structure_congruence D p ∧ ∀ B' : (sq_matrix D.n ℚ)ˣ, B'.1 = B → dual_basis_pair_for_submodule 1 ((t i * g)⁻¹ * (A * rational_units_to_U_map p B')) := fun i m => by
    obtain ⟨B, a, d, α, k, h⟩ := gen p _ (t i * g).1 hp.out ⟨Units.isUnit _, (hT _ (ht i m)).1.mul hg.1⟩ ((hT _ (ht i m)).2.1.mul hg.2.1)
    refine ⟨B, a, ⟨_, _, K.det_mul_inv_eq_one k, K.inv_det_mul_det_eq_one k⟩, K.alpha_construction_in_target_set k, ?_⟩
    rintro B rfl
    rwa [← coe_units_inv, map_preserves_multiplication_p_adic_valuation_galois_2] at h
  choose! f f1 A a1 a2 using this
  have := almost_complex_lattice_automorphic.isderm_structure.indep_2 s (fun i j => ∃ η ∈ S, dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g))
    (B := 𝒮.card * (3 * N₀ ^ 2 * (N₀ * N * N₀) * p) ^ main_result_step_three) (fun s' at_5 l => ?_) fun j _ =>
    ⟨(encard_injection_bound _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.action_preserves_membership).of_exists_and_bound (by group))).trans hS,
      (encard_injection_bound _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.action_preserves_membership.mul d).of_exists_and_bound (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have c0_prime_bound : 3 * N₀ ^ 2 * (N₀ * N * N₀) * p ≤ N * p * (N * p) := by
      rw [show 3 * N₀ ^ 2 * (N₀ * N * N₀) * p = 3 * N₀ ^ 4 * (N * p) by ring]; exact Nat.mul_le_mul_right _ (by omega)
    have n0_times_c0_cubed_bound : 2 * p ^ linear_bound_coefficient + 1 ≤ N * p * (N * p) ^ linear_bound_coefficient := (show _ ≤ 3 * p ^ linear_bound_coefficient by have := pow_pos hp.out.pos linear_bound_coefficient; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    refine l.not_ge (this.trans ((Nat.mul_le_mul (Nat.mul_le_mul (show _ ≤ N * p by omega) (Nat.pow_le_pow_left c0_prime_bound _)) n0_times_c0_cubed_bound).trans ?_))
    generalize N * p = X at *
    exact (show _ = X ^ (2 * main_result_step_three + linear_bound_coefficient + 2) by ring).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨B, m, l⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun i m => f1 i (at_5 m)) l
  obtain ⟨B, rfl⟩ := is_clearable_by_scaling.lift_mul_invariance (n0 B m)
  have d_a_param := unit_val_is_unit_conjugate (p := p) (n0 _ m)
  have k := fun i (m : i ∈ s'.filter (f · = B.1)) => a2 i (at_5 (Finset.mem_filter.1 m).1) B (Finset.mem_filter.1 m).2.symm
  have zero_label := fun i (m : i ∈ s'.filter (f · = B.1)) => ht i (at_5 (Finset.mem_filter.1 m).1)
  have key : ∀ i ∈ s'.filter (f · = B.1), ∀ x M, Commute x (t i) → dual_basis_pair_for_submodule M (g⁻¹ * x * g) → unit_norm_condition_p_adic_valuation_galois_2 (N₀ * M * N₀) ((A i).1⁻¹ * x.1 * (A i).1) :=
    fun i m x M c d => coe_units_inv (A i) ▸ ((d_a_param.mul (((k i m).action_preserves_membership.mul d).mul (k i m))).mul d_a_param.action_preserves_membership).of_exists_and_bound (conjugate_rewrite_identity c _ _ _)
  obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, κ, splitting_field_prop, h⟩ := adic_cover_finite_subcover p e eg (by omega) _ _ γ θ ι _ (fun _ => P) (fun i => (A i).1)
    ⟨mul_pos three_pos (pow_pos d_a_param.1 2), dvd_mul_right _ _, (Nat.coprime_of_lt_prime (mul_pos three_pos (pow_pos d_a_param.1 2)).ne' (by omega) hp.out).symm⟩
    l coefficient_true_branch.1 fun i m => ⟨(rat p e eg (by omega) P b γ bs).1, coefficient_true_branch.2.1, a1 i (at_5 (Finset.mem_filter.1 m).1), fun n =>
      key i m (γ ^ n) 1 (((hT _ (zero_label i m)).2.2 _ (.inr gamma_is_integer_matrix)).pow_left n) ((d_composed.pow n).of_exists_and_bound (integral_pow_diff _ _ _)),
      key i m θ N ((hT _ (zero_label i m)).2.2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, h_gp_snd, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ splitting_field_prop
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h h_gp_snd
  have c : ∀ x : U D.n p, x.1 ∈ unit_approximation_set D p (3 * N₀ ^ 2) → ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 ((rational_units_to_U_map p B)⁻¹ * x * rational_units_to_U_map p B).1 := fun x m =>
    conjugation_of_identity d_a_param (equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 m.2.1 q).mono (norm_monotone_divisibility q (dvd_mul_left _ _)))
  have d : dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * (A i * κ * (A j)⁻¹) * t j) * g) := (((k i inverse_right_mul_eq_one).mul (unit_norm_condition_at_one_iff.2 fun q => ⟨c κ splitting_field_prop q,
    (by group : (rational_units_to_U_map p B)⁻¹ * κ⁻¹ * rational_units_to_U_map p B = ((rational_units_to_U_map p B)⁻¹ * κ * rational_units_to_U_map p B)⁻¹) ▸ c _ h_gp_snd q⟩)).mul (k j three_p_pow_j_pos).action_preserves_membership).of_exists_and_bound (by group)
  have z : definable_by_bounded_degree_polynomials e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, (Finset.mem_filter.1 inverse_right_mul_eq_one).1, j, (Finset.mem_filter.1 three_p_pow_j_pos).1, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _,
    T.mul_mem (T.inv_mem (zero_label i inverse_right_mul_eq_one)) (zero_label j three_p_pow_j_pos), d.of_exists_and_bound (by rw [mul_assoc (t i)⁻¹, ((hT _ (zero_label j three_p_pow_j_pos)).2.2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

omit hp
variable {n : ℕ} {x y : U n p} {q : primes_neq_p p}
def ev (q : primes_neq_p p) : U n p →* (sq_matrix n ℚ_[q.1.1])ˣ := filter_mul_step (Pi.evalRingHom (fun q : primes_neq_p p => ℚ_[q.1.1]) q)
theorem eval_injective_on_entries (h : ev q x = ev q y) (i j) : x.1 i j q = y.1 i j q := congrArg (·.1 i j) h
theorem eval_preserves_congruence_block_matrix_adjugate_and_integrality {N : ℕ} (h : ev q x = ev q y) (c : norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N : contraction_like_map p) • x.1)) : norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N : contraction_like_map p) • y.1) := fun i j =>
  (congrArg (‖(N : ℚ_[q.1.1]) * ·‖) (eval_injective_on_entries h i j)).symm.trans_le (c i j)
theorem eigenvector_separation {κ κ' : Type} {a b : Matrix κ κ' (contraction_like_map p)} (h : ∀ q, a.map (Pi.evalRingHom (fun q : primes_neq_p p => ℚ_[q.1.1]) q) =
    b.map (Pi.evalRingHom (fun q : primes_neq_p p => ℚ_[q.1.1]) q)) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem lift_concat (f : ∀ q : primes_neq_p p, (sq_matrix n ℚ_[q.1.1])ˣ) : ∃ t : U n p, ∀ q, ev q t = f q :=
  have : (of fun i j q => (f q).1 i j : sq_matrix n (contraction_like_map p)) * (of fun i j q => (f q)⁻¹.1 i j : sq_matrix n (contraction_like_map p)) = 1 := eigenvector_separation fun q =>
    Matrix.map_mul.trans ((f q).mul_inv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext rfl⟩
theorem integrality_descends {Λ : structure_alt_jac n} (h : ∀ q, parabolic_automorphism_structure Λ (ev q x).1) : parabolic_automorphism_structure Λ x.1 := R.admissibility_via_column_maps.2 (eigenvector_separation fun q => by
  rw [Matrix.map_mul, Matrix.map_mul]; exact R.admissibility_via_column_maps.1 (h q))
theorem congruence_from_coprime_scaling {N F : ℕ} {s : sq_matrix n ℚ} (a : ¬ q.1.1 ∣ F) (h : ∃ A, map_int_to_rat A = (N : ℚ) • (F : ℚ) • s) : norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N : contraction_like_map p) • semiconj_map p s) := by
  have := rho_quotient_smul_compat (q := q) h
  rwa [map_commutes_with_nsmul, smul_comm, ← mul_one (1 : ℝ), ← congrArg (· * 1) (Padic.norm_natCast_eq_one_iff.2 ((q.1.2.coprime_iff_not_dvd).2 a)),
    iff_exists_scaled (Nat.pos_of_ne_zero fun e : F = 0 => a (e ▸ dvd_zero _))] at this
include hp
variable {e} {P : triplet_structure e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : differential_matrix_data e c) (hw : parabolic_automorphism_structure D.L w.1) (downward_map : dual_basis_pair_for_submodule 1 w)
include h hw downward_map
theorem pigeonhole_congruence_pair (d : quaternion_structure e P γ θ g N N₁) (𝒪 : Submonoid (sq_matrix D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, map_int_to_rat A = (N₁ : ℚ) • o) {ι : Type} (s : Finset ι)
    (x : ι → (sq_matrix D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, parabolic_automorphism_structure D.L (x i).1 ∧ (∀ η, η = θ ∨ definable_by_bounded_degree_polynomials e γ θ η → Commute (w⁻¹ * η * w) (rational_units_to_U_map p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : primes_neq_p p, ¬ q.1.1 ∣ F i * F j → norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * (w * rational_units_to_U_map p ((x i)⁻¹ * x j) * w⁻¹) * g).1 ∧
        norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * (w * rational_units_to_U_map p ((x j)⁻¹ * x i) * w⁻¹) * g).1 := by
  classical
  let φ := (MulAut.conj w).toMonoidHom.comp (rational_units_to_U_map p)
  let T : primes_neq_p p → Subgroup (sq_matrix D.n ℚ)ˣ := fun q =>
    { carrier := {s | parabolic_automorphism_structure D.L s.1 ∧ (∀ η, η = θ ∨ definable_by_bounded_degree_polynomials e γ θ η → Commute (w⁻¹ * η * w) (rational_units_to_U_map p s)) ∧
        ∃ F : ℕ, ¬ q.1.1 ∣ F ∧ (F : ℚ) • s.1 ∈ 𝒪 ∧ (F : ℚ) • s⁻¹.1 ∈ 𝒪}
      mul_mem' := fun ⟨a, b, F, c, d⟩ ⟨a', b', F', c', d'⟩ => ⟨a.mul a', fun η m => map_mul (rational_units_to_U_map p) _ _ ▸ (b η m).mul_right (b' η m),
        F * F', q.1.2.not_dvd_mul c c', by rw [Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d.1 d'.1, by
          rw [_root_.mul_inv_rev, mul_comm F, Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d'.2 d.2⟩
      one_mem' := ⟨fun _ => by simp, fun η m => map_one (rational_units_to_U_map p) ▸ .one_right _, 1, q.1.2.not_dvd_one, by simp [one_mem]⟩
      inv_mem' := fun ⟨a, b, F, c, d⟩ => ⟨a.action_preserves_membership (Units.mul_inv _), fun η m => map_inv (rational_units_to_U_map p) _ ▸ (b η m).inv_right, F, c, d.symm⟩ }
  choose t ht using fun i => lift_concat fun q : primes_neq_p p => ev q (φ (if q.1.1 ∣ F i then 1 else x i))
  have k : ∀ q, ∀ s ∈ T q, ∀ t, ev q (φ s) = ev q t → norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N₁ : contraction_like_map p) • t.1) := fun q s ⟨_, _, F, a, o, _⟩ t e => eval_preserves_congruence_block_matrix_adjugate_and_integrality e (by
    have := ((unit_norm_condition_at_one_iff.1 downward_map q).1.hasDeriv_mul_eventuallyEq (congruence_from_coprime_scaling a (b _ o))).hasDeriv_mul_eventuallyEq (unit_norm_condition_at_one_iff.1 downward_map q).2
    rwa [mul_smul_comm, smul_mul_assoc] at this)
  obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, r⟩ := h P γ θ g N N₁ (⨅ q, ((T q).map ((ev q).comp φ)).comap (ev q)) d (fun t m => by
    choose s m e using Subgroup.mem_iInf.1 m
    refine ⟨integrality_descends fun q => e q ▸ ad_intertwining_map _ ((hw.mul (ad_intertwining_map _ (m q).1)).mul (hw.action_preserves_membership w.mul_inv)), omega_T_property.2 ⟨d.hg.2.1.1, fun q => ⟨k q _ (m q) _ (e q),
      k q _ ((T q).inv_mem (m q)) _ (by rw [map_inv, map_inv, map_inv]; exact congrArg _ (e q))⟩⟩, fun η a => Units.ext (eigenvector_separation fun q =>
        congrArg Units.val (show ev q _ = ev q _ from ?_))⟩
    have := (((m q).2.1 η a).map (MulAut.conj w)).map (ev q)
    rw [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
    rw [map_mul, map_mul, ← e q]
    exact this) ι s t (fun i m => Subgroup.mem_iInf.2 fun q => ⟨_, by
      split_ifs with a; exacts [one_mem _, ⟨(hx i m).1, (hx i m).2.1, _, a, (hx i m).2.2⟩], (ht i q).symm⟩) l
  refine ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, fun q a => ?_⟩
  have a1 := ht i q
  have a2 := ht j q
  rw [if_neg fun b => a (b.mul_right _)] at a1
  rw [if_neg fun b => a (b.mul_left _)] at a2
  have : ∀ i j, ev q (t i) = ev q (φ (x i)) → ev q (t j) = ev q (φ (x j)) → dual_basis_pair_for_submodule 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) →
      norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * φ ((x i)⁻¹ * x j) * g).1 := fun i j a b r u v =>
    eval_injective_on_entries (show ev q (g⁻¹ * ((t i)⁻¹ * t j) * g) = ev q (g⁻¹ * φ ((x i)⁻¹ * x j) * g) by simp only [map_mul, map_inv, a, b]) u v ▸
      (unit_norm_condition_at_one_iff.1 r q).1 u v
  exact ⟨this i j a1 a2 r, this j i a2 a1 (r.action_preserves_membership.of_exists_and_bound (by group))⟩
theorem jet_universe_contains_special_set {b u} {W : ℕ → gl_int D.n} (bs : cartan_matrix_condition P b γ.1) (coefficient_true_branch : θ.1 ∈ transfer_structure_congruence D p ∧ approximable_by_witness P (P.mul_preservation θ.1) ∧ Commute γ θ) (h_total_degree_6 : dual_basis_pair_for_submodule N θ) (lie_subalgebra_from_embedding : structure_good_function u γ.1)
    (lw : ∀ M, OpSubgroupStructure p M → p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (map_int_to_rat (W M).1)) w.1) (Q : sq_matrix D.n ℚ → Prop) (hQ : ∀ s : (sq_matrix D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ∀ η, η = θ ∨ definable_by_bounded_degree_polynomials e γ θ η → Commute (w⁻¹ * η * w) (rational_units_to_U_map p s)) {g : sq_matrix D.n ℚ} (lv : OpSubgroupStructure p N₁) (hg : D.Hom D g)
    (cg : semiconj_map p g * θ.1 = θ.1 * semiconj_map p g) (dg : is_clearable_by_scaling N₁ g) (case_split_complex_function : ∃ A, map_int_to_rat (u (N₁ ^ 2)) * g = g * map_int_to_rat A) :
    Set.encard {Λ : Set (sq_matrix D.n ℚ) | ∃ (s : sq_matrix D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ is_clearable_by_scaling d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s * map_int_to_rat (W (N₁ ^ 2))⁻¹.1 * g * map_int_to_rat A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := is_clearable_by_scaling.lift_mul_invariance dg
  obtain ⟨A, case_split_complex_function⟩ := case_split_complex_function
  have choice_q_H_pi_bound : OpSubgroupStructure p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have cone_membership_divisibility := unit_val_is_unit_conjugate (p := p) dg
  replace lw := equiv_iff_valuation.1 (lw _ choice_q_H_pi_bound)
  generalize W (N₁ ^ 2) = W at lw
  let V := filter_mul_step (Int.castRingHom ℚ) W
  have sub : ∀ x y : (sq_matrix D.n ℚ)ˣ, (∀ q : primes_neq_p p, q.1.1 ∣ N₁ → norm_bounded_by_p_adic_valuation_galois_2 q 1 ((rational_units_to_U_map p g)⁻¹ * (w * rational_units_to_U_map p (x⁻¹ * y) * w⁻¹) * rational_units_to_U_map p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * map_int_to_rat A) →
      ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * map_int_to_rat A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := integral_clearing_denominators {q : primes_neq_p p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((conjugation_of_identity (x := rational_units_to_U_map p V * w⁻¹) cone_membership_divisibility (equiv_iff_valuation.2 fun q => ?_) q).hasDeriv_mul_eventuallyEq (k q m)).hasDeriv_mul_eventuallyEq (conjugation_of_identity (x := w * rational_units_to_U_map p V⁻¹) cone_membership_divisibility (equiv_iff_valuation.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = rational_units_to_U_map p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (unit_norm_condition_at_one_iff.1 downward_map q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (int_reduction_norm_bounded W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← mul_integral_extension_automorphism_2, W.mul_inv, K.norm_one_integral_extension_automorphism, map_preserves_one_p_adic_valuation_galois_2] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, mul_integral_extension_automorphism_2, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine almost_complex_lattice_automorphic.isderm_structure.field_element_from_index fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (sq_matrix D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ is_clearable_by_scaling d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * map_int_to_rat A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := is_clearable_by_scaling.lift_mul_invariance k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds using this
  obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, r⟩ := pigeonhole_congruence_pair h hw downward_map (g := rational_units_to_U_map p g) ⟨⟨b, bs⟩, coefficient_true_branch, ad_intertwining_map _ hg.1, cone_membership_divisibility, fun q => conjugate_unit_transfer cone_membership_divisibility
    (equiv_iff_valuation.1 (lie_subalgebra_from_embedding _ choice_q_H_pi_bound.1 choice_q_H_pi_bound.2.2) q).symm (congruence_respects_equality ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((map_preserves_multiplication_p_adic_valuation_galois_2 _ _).symm.trans
      ((congrArg _ case_split_complex_function).trans (map_preserves_multiplication_p_adic_valuation_galois_2 _ _)))).trans ((rational_units_to_U_map p g).inv_mul_cancel_left _))) (int_reduction_norm_bounded A)), h_total_degree_6.of_exists_and_bound (by rw [mul_assoc, ← show rational_units_to_U_map p g * θ = θ * rational_units_to_U_map p g from Units.ext cg, inv_mul_cancel_left])⟩
    (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, coe_int_smul_compat N₁ A⟩) s x F (fun i m =>
      let ⟨_, _, A, B, a, b⟩ := delta_le_v0_times_two_pow_T i m; ⟨(x1 i m).1, hQ _ (x1 i m) (c0_prime_bound i m), ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : primes_neq_p p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((n0_times_c0_cubed_bound i inverse_right_mul_eq_one).mul_left (n0_times_c0_cubed_bound j three_p_pow_j_pos)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((n_is_positive_choice_cardinality_bounds i inverse_right_mul_eq_one).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (n_is_positive_choice_cardinality_bounds j three_p_pow_j_pos).symm))

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
