import Proofs.galois_equivariance_proximity
import Proofs.p_adic_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

theorem p_adic_norm_bound {n l : ℕ} [Fact l.Prime] {x : Fin n → ℚ_[l]} {z : ℚ_[l]} {t : ℝ} {m : ℕ} (ht : t * l ^ m < l)
    (H : ∀ s, 0 ≤ s → (∀ i, ‖x i‖ ≤ s) → ‖z‖ ≤ t * s) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ i, ‖x i‖ ≤ s) : ‖z‖ ≤ ((l : ℝ) ^ m)⁻¹ * s := by
  have p_adic_prime_nonzero : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  by_cases e : x = 0
  · exact ((H 0 le_rfl fun i => by simp [e]).trans_eq (mul_zero t)).trans (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 e
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (‖x ·‖) ⟨i, Finset.mem_univ i⟩
  have p : 0 < ‖x j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (z / x j) (-m)).2 (by
    rw [norm_div, zpow_add_one₀ p_adic_prime_nonzero.ne', _root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    exact ((div_le_iff₀ p).2 (H _ p.le fun i => hj i (Finset.mem_univ i))).trans_lt ((lt_div_iff₀ (by positivity)).2 ht))
  rw [norm_div, div_le_iff₀ p, _root_.zpow_neg, zpow_natCast] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h j) (by positivity))

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] (v : Val K)
def cyclotomic_field_class (h : vec_2 n K) (r : ℝ) (g : sq_matrix n K) : Prop :=
  ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → OpSubgroupStructure v s x → ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (|r| * s) (g *ᵥ x - y)
variable {L v} {g : GL (Fin n) K} {h : vec_2 n K} {r : ℝ}
theorem membership_approximation_iff : g ∈ peirce_condition L v h r ↔ (lifting_condition_integrality_embedding_bounded v 1 g.1 ∧ cyclotomic_field_class L v h r g.1) ∧ lifting_condition_integrality_embedding_bounded v 1 g⁻¹.1 ∧ cyclotomic_field_class L v h r g⁻¹.1 := Submonoid.mem_units_iff _ _
theorem membership_near_identity_iff : g ∈ bounded_kernel_set L v r ↔ g ∈ G L K ∧ (lifting_condition_integrality_embedding_bounded v 1 g.1 ∧ lifting_condition_integrality_embedding_bounded v |r| (g.1 - 1)) ∧ lifting_condition_integrality_embedding_bounded v 1 g⁻¹.1 ∧ lifting_condition_integrality_embedding_bounded v |r| (g⁻¹.1 - 1) :=
  Subgroup.mem_inf.trans (and_congr_right' (Submonoid.mem_units_iff _ _))
theorem valuation_rank_subtraction {a : Type} {x y : a → K} (p : OpSubgroupStructure v r x) (q : OpSubgroupStructure v r y) : OpSubgroupStructure v r (x - y) := by
  rw [sub_eq_add_neg]; exact OpSubgroupStructure.add p fun i => by simpa using q i
end

variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
theorem ext_preserves_valuation_rank {r : ℝ} (height_zero_real : 0 ≤ r) {A : sq_matrix D.n K} (h : lifting_condition_integrality_embedding_bounded v r A) : lifting_condition_integrality_embedding_bounded v r (b.ext K A) := fun i j => by
  rw [transfer_data_structure_weight_decomposition_proximity.ext, Matrix.sum_apply]
  refine sum_bounded_by _ height_zero_real fun k _ => ?_
  simpa only [one_mul, mul_one] using ((show lifting_condition_integrality_embedding_bounded v 1 (matrix_int_cast K (b.O k * b.ι)) from fun _ _ => valuation_int_le_one_weight_decomposition_proximity v _).mul h one_pos.le height_zero_real).mul
    (show lifting_condition_integrality_embedding_bounded v 1 (matrix_int_cast K (b.X k)) from fun _ _ => valuation_int_le_one_weight_decomposition_proximity v _) (by positivity) one_pos.le i j
theorem ext_sub_one_identity (A : sq_matrix D.n K) : b.ext K A - 1 = b.ext K (A - 1) := by
  have := congrArg (Int.castRingHom K).mapMatrix b.one.1
  rw [map_one, map_sum] at this
  rw [← this, transfer_data_structure_weight_decomposition_proximity.ext, transfer_data_structure_weight_decomposition_proximity.ext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, RingHom.mapMatrix_apply, factorial_power_bound_inductive_growth_and_conjugacy_bounds]; rfl
end

variable {l : ℕ} [Fact l.Prime] {v : transcendental_witness l}
theorem approximation_main_theorem (hε : ε ∈ exists_commute D.L ℂ) {k : sq_matrix D.n ℚ_[l]} {k₁ : sq_matrix D₁.n ℚ_[l]}
    (e : ∀ σ : fixed_weight_structure, b.J'.map σ * k₁.map v.κ = k.map v.κ * b.J'.map σ) (i_two_ge_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 k₁) {h : vec_2 D₁.n ℚ_[l]} {h₀ : vec_2 D.n ℂ}
    (hc : ∀ σ : fixed_weight_structure, b.J'.map σ *ᵥ (v.κ ∘ h) = 0 ∨ ∃ ρ, v.direct_sum_decomposition ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h) = ρ ∘ h₀) {r B : ℝ} {c m : ℕ}
    (f : cyclotomic_field_class D.L v.toVal h₀ r (k.map v.κ)) (z : bounded_representation_data D₁.L c h) (e_base_sequence : 0 ≤ B)
    (g : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad D₁.L ℂ (v.κ ∘ h)}, lifting_condition_integrality_embedding_bounded v.toVal B π ∧ ∀ i, ∀ y ∈ wt D₁.L (v.κ ∘ h) i,
      (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (N : B * (l ^ q.factorization l * (|r| * l ^ q.factorization l)) * l ^ m < l) : cyclotomic_field_class D₁.L (p_adic_val l) h ((l : ℝ) ^ m)⁻¹ k₁ := by
  intro i x max_bound_bounded_arithmetic_instances_3_2 s s0 lx
  obtain ⟨π, p1, p2, two_pow_le_ack_three⟩ := g {j | ¬ j ≤ i}
  rw [Algebra.adjoin_singleton_eq_range_aeval] at p1
  obtain ⟨p, p1⟩ := p1
  obtain ⟨π, rfl⟩ : ∃ π' : sq_matrix D₁.n ℚ_[l], π'.map v.κ = π := ⟨_, by rw [aeval_map_ring_homomorphism, good_filter]; exact p1⟩
  have l1 : (1 : ℝ) ≤ l ^ m := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
  have A : OpSubgroupStructure (p_adic_val l) (((l : ℝ) ^ m)⁻¹ * s) (π *ᵥ k₁ *ᵥ x) := fun j => p_adic_norm_bound N (fun s s0 lx => by
    have : ∀ σ : fixed_weight_structure, ∃ y ∈ lo D.L (b.J'.map σ *ᵥ (v.κ ∘ h)) i, OpSubgroupStructure v.toVal (|r| * (l ^ q.factorization l * s))
        (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y) := fun σ => by
      have a1 := intertwiner_preserves_lower_space (hom b hε σ _) (intertwiner_preserves_lo v.κ max_bound_bounded_arithmetic_instances_3_2)
      have a2 := (matrix_norm_bound_under_field_automorphism v b.quarter_min.2.1 b.rat.2.2.2.1 σ).fin_enum_to_poly_ring (kappa_norm_equiv.2 lx) (by positivity) s0
      generalize b.J'.map σ *ᵥ (v.κ ∘ x) = u at a1 a2
      rcases hc σ with c0 | ⟨ρ, d, c0⟩ <;> rw [c0] at a1 ⊢
      · refine ⟨_, intertwiner_preserves_lower_space (A := k.map v.κ) (by simp [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]) a1, fun j => ?_⟩
        rw [sub_self, Pi.zero_apply, map_zero]; positivity
      · obtain ⟨y, one_le_y_x, -, y2⟩ := f i (ρ.symm ∘ u) (by simpa only [show ρ.symm ∘ ρ ∘ h₀ = h₀ from equiv_inv_left_cancel ρ.symm h₀] using intertwiner_preserves_lo ρ.symm a1) _
          (by positivity) ((rho_preserves_norm_vec (symm_approximation_and_galois_equivariance d)).2 a2)
        exact ⟨_, intertwiner_preserves_lo ρ one_le_y_x, by simpa only [f_comp_sub, map_submodule_by_linear, rho_fixes_matrix_kappa d, equiv_inv_left_cancel] using (rho_preserves_norm_vec d).2 y2⟩
    choose y one_le_y_x y2 using this
    have E : v.κ ∘ (π *ᵥ k₁ *ᵥ x) = π.map v.κ *ᵥ ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ) := by
      rw [map_submodule_by_linear, map_submodule_by_linear, def_symmetric_difference_op b (k₁.map v.κ *ᵥ _), mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mulVec_sub, mulVec_sub, prop_holds_on_sup_weight_spaces (π.map v.κ *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
        (fun j a y m => (two_pow_le_ack_three j y m).2 (not_not.2 a)) (intertwiner_preserves_lower_space (hom' b hε σ _) (one_le_y_x σ)), sub_zero, mulVec_mulVec _ (b.J'.map σ), e,
        ← mulVec_mulVec]
    have := p2.fin_enum_to_poly_ring (x := ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ)) (fun j => by
      rw [Finset.sum_apply]
      exact sum_bounded_by _ (by positivity) fun σ _ => (matrix_norm_bound_under_field_automorphism v b.quarter_min.2.1 b.rat.2.2.1 σ).fin_enum_to_poly_ring (y2 σ) (by positivity) (by positivity) j)
      e_base_sequence (by positivity : (0 : ℝ) ≤ l ^ q.factorization l * (|r| * (l ^ q.factorization l * s)))
    rw [← E] at this
    exact (kappa_norm_equiv.1 this j).trans_eq (by ring)) s0 lx
  refine ⟨k₁ *ᵥ x - π *ᵥ k₁ *ᵥ x, weight_space_determination_of_homomorphism z (fun y => y - π *ᵥ y ∈ lo D₁.L h i) (by simp) (fun x y p q => by
      simpa only [mulVec_add, add_sub_add_comm] using add_mem p q) (fun j _ y m => ?_) _,
    valuation_rank_subtraction (one_mul s ▸ i_two_ge_one.fin_enum_to_poly_ring lx one_pos.le s0) fun j => (A j).trans (mul_le_of_le_one_left s0 (inv_le_one_of_one_le₀ l1)), ?_⟩
  · have := two_pow_le_ack_three j _ ((weight_space_equiv_under_reindex v.κ).2 m)
    rw [← map_submodule_by_linear, ← f_comp_zero v.κ] at this
    by_cases a : j ≤ i
    · rw [comp_injective_on_functions _ (this.2 (not_not.2 a)), sub_zero]; exact wt_subset_lo a m
    · rw [comp_injective_on_functions _ (this.1 a), sub_self]; exact zero_mem _
  · rwa [sub_sub_cancel, abs_of_nonneg (by positivity)]

theorem zmod_to_one_point (hE : algebra_extension_step) : local_membership_condition_weight_decomposition_proximity_3 := by
  intro c c₁
  obtain ⟨N, hN⟩ := spectral_projection_statement_weight_decomposition_proximity_3 c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, eisenstein_e2, -, -, num, span_of_algebra_map_image⟩ := κ.on l m
  rw [eisenstein_e2]
  generalize κ.d l m = d at span_of_algebra_map_image
  have hε := s.determinant_nat_abs.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : partition_data κ.b (τ.v l) d.e₁ := ⟨span_of_algebra_map_image.on.1, fun σ n => (span_of_algebra_map_image.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have height_zero_real := (τ.pl l m).2.2.2.1
  have ok : base_change_data κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← map_special_matrix_preserved (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ bounded_kernel_set D.L (p_adic_val l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : rho_commutes_with_smul (τ.v l) k ∈ poly_p τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 k₁ ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], cyclotomic_field_class κ.D₁.L (p_adic_val l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have i_two_ge_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 k₁ := a1 ▸ ext_preserves_valuation_rank κ.b one_pos.le (membership_near_identity_iff.1 hk).2.1.1
    refine ⟨⟨i_two_ge_one, by rw [a1, ext_sub_one_identity]; exact ext_preserves_valuation_rank κ.b (abs_nonneg _) (membership_near_identity_iff.1 hk).2.1.2⟩, fun h mul_height_exp_bound_algebraic_dependence_transfer_3 => ?_⟩
    have z : bounded_representation_data κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 mul_height_exp_bound_algebraic_dependence_transfer_3 with rfl | rfl
      exacts [d.ty.1.level_c_preservation.1, d.ty.2]
    refine approximation_main_theorem κ.b hε a2 i_two_ge_one (h₀ := τ.h) (fun σ => ?_) (membership_approximation_iff.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((bounded_invariant_under_composition _).2 z)
      (kappa_norm_equiv.2 (d.extract_witness_from_existential_bounded_field_degree_framework.1 h (by rcases List.mem_pair.1 mul_height_exp_bound_algebraic_dependence_transfer_3 with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 mul_height_exp_bound_algebraic_dependence_transfer_3 with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, span_of_algebra_map_image.on.2.2.1 ▸ b⟩
      · by_cases n : is_pull_family (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← map_submodule_by_linear, d.cut.2.2.2.2, f_comp_zero, mulVec_zero])
        · exact (span_of_algebra_map_image.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos height_zero_real, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) height_zero_real.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have eval_poly_mv_at : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, double_submodule_via_product⟩ := H k hk p0 k₁.1 (by rw [eval_poly_mv_at])
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := H k⁻¹ (inv_mem hk) (map_inv (rho_commutes_with_smul (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [eval_poly_mv_at]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← eval_poly_mv_at] at a2
  obtain ⟨⟨⟨section_map_morphism_pullback, perm_cond_apply⟩, pt⟩, -⟩ := p0
  replace perm_cond_apply := fun σ : fixed_weight_structure => mem_center_iff_commutes.1 perm_cond_apply _ ⟨σ, rfl⟩
  replace pt := fun a m => stabilizer_membership.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (rho_commutes_with_smul (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (group_G_membership.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨membership_near_identity_iff.2 ⟨g₁, u1, w_of_EE_identity⟩, mem_center_iff_commutes.2 ?_⟩, stabilizer_membership.2 ?_⟩, membership_approximation_iff.2 ⟨⟨u1.1, double_submodule_via_product _ (by simp)⟩, w_of_EE_identity.1, w_of_WEx_identity _ (by simp)⟩⟩,
    membership_approximation_iff.2 ⟨⟨u1.1, double_submodule_via_product _ (by simp)⟩, w_of_EE_identity.1, w_of_WEx_identity _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.is_rational_idempotent_cancel_matrix (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, ← Matrix.mul_assoc, span_of_algebra_map_image.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, span_of_algebra_map_image.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (perm_cond_apply (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine matrix_eq_of_map_eq (τ.v l).κ (matrix_equality_from_jprime κ.b fun σ => ?_)
      have := centralizer_singleton_membership.1 ((s.determinant_nat_abs.1.ww.2.2.2.2.2.2.2 _ (G_map_ring_hom (σ.symm : ℂ →+* ℂ) section_map_morphism_pullback)).1 (centralizer_singleton_membership.2 (matrix_eq_of_map_eq σ (by
        rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds]; exact (double_map_cancel σ (rho_commutes_with_smul (τ.v l) k).1).symm ▸ perm_cond_apply σ))) fun a m => stabilizer_membership.2 (comp_injective_on_functions σ (by
        rw [map_submodule_by_linear]; exact (double_map_cancel σ (rho_commutes_with_smul (τ.v l) k).1).symm ▸ pt _ (map_le_map_mulVecLin σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← double_map_cancel σ (k.1.map _), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds]; exact congrArg (Matrix.map · σ) this
      rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, decomposition_kappa_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.downward_map.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.downward_map.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have g_inverse_lipschitz : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [f_comp_sub, map_submodule_by_linear, mulVec_sub, mulVec_mulVec, span_of_algebra_map_image.on.2.1, ← mulVec_mulVec, span_of_algebra_map_image.on.2.2.2]
    have := t.rational_idempotent_cancel_vector (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [map_submodule_by_linear, mulVec_mulVec, a3, ← mulVec_mulVec, g_inverse_lipschitz]
      rcases τ.top_level_sigma_equals_base.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.determinant_nat_abs.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
