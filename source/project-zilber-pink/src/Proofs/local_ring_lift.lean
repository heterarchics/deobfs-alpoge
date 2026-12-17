import Proofs.weight_orthogonality_transfer
import Proofs.graded_hopf_torus_diag
import Proofs.root_group_frobenius
import Proofs.weight_centralizer_graded
import Proofs.pade_approx_presentation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : lie_algebra_basis_structure l}

theorem eigenvector_membership_in_submonoid {F : Type} [Field F] [Finite F] (shifted_finsupp_construction : diag_generated_subgroup_is_full F) {u : Fˣ} (hu : 16 < orderOf u) (γ : unit_separated_ring H F) (δ : graded_hopf_algebra_structure H F) {k : Type} [Field k] (χ : F →+* k)
    {S : Submonoid (sq_matrix n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (hi : H.wt i ≠ 0) {π : sq_matrix n k} (pc : ∀ y, Commute π (ad H.L k y))
    (pi : π *ᵥ Pi.single i 1 = Pi.single i 1) {bounded_prime_predicate : Set (Fin n)} (one_le_I_one : ∀ b ∈ bounded_prime_predicate, π *ᵥ Pi.single b 1 = 0)
    (one_le_two_pow_nat : ∀ b, H.wt b ≠ 0 → b ∉ bounded_prime_predicate → π *ᵥ Pi.single b 1 = Pi.single b 1) {g} (hg : g ∈ S)
    (cm : ∀ ν u, H.wt i ⬝ᵥ ν = 0 → (∀ b ∈ bounded_prime_predicate, H.wt b ⬝ᵥ ν = 0) → g * H.nat_poly_bound_growth_bound_predicates ν u = H.nat_poly_bound_growth_bound_predicates ν u * g)
    {v : vec_2 n k} {z : k} (v0 : v ≠ 0) (predicate_from_base_condition : π *ᵥ v = v) (boolean_component_weight : χ.mapMatrix g *ᵥ v = z • v) (hz : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  classical
  have γ' := γ.map χ
  have pa : ∀ y, ad H.L k (π *ᵥ y) = π * ad H.L k y := fun y => Matrix.ext_of_mulVec_single fun b => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie y, mulVec_neg]
  have z0 : ∀ {a a' m ν}, weight_pair_condition H a a' m ν → π *ᵥ Pi.single a 1 = Pi.single a 1 → ∀ b ∈ bounded_prime_predicate, H.wt b ⬝ᵥ ν = 0 := fun {a a' m ν} c e b f => by
    obtain ⟨q, hq, relation_B_unique⟩ := γ'.unit_factor_of_two (γ'.matrix_block_embedding c)
    have e1 := pa (Pi.single a 1)
    have e2 := c.commutator_span γ'.tohypothesis_structure_nonzero_weights hq (single_in_weight_submodule_algebraic_group_decomposition b)
    rw [e] at e1
    rw [e1, mulVec_mulVec, mul_assoc, ((pc _).mul_right (pc _)).eq, (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec _ _ π, one_le_I_one b f, mulVec_zero, mulVec_zero,
      mulVec_zero, zero_add] at e2
    exact by_contra fun t => ((differential_order.small γ'.tohypothesis_structure_nonzero_weights t (by have := c.extract_witness_from_existential_bounded_field_degree_framework b; omega) (by have := c.extract_witness_from_existential_bounded_field_degree_framework b; omega)).mul relation_B_unique).ne_zero (by simpa using congrFun e2 b)
  obtain ⟨j, m, ν, c⟩ := γ.constant_direction_field.sub_module_action_property hi
  have pj := one_le_two_pow_nat j c.weight_at_j_nonzero fun f => by have := z0 c pi j f; have := c.delta_eq_difference; omega
  let A := AddSubgroup.zmultiples (H.wt i)
  have hA : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ A ↔ a = i ∨ a = j) := fun a f => ⟨fun ⟨s, e⟩ => by
    have := c.extract_witness_from_existential_bounded_field_degree_framework a
    rw [← e, smul_dotProduct, c.two, smul_eq_mul] at this
    obtain rfl | rfl | rfl : s = 1 ∨ s = -1 ∨ s = 0 := by omega
    exacts [.inl (H.one _ _ (by simp [← e]) f), .inr (H.one _ _ (by simp [← e, c.neg_2]) f), (f (by simp [← e])).elim],
    by rintro (rfl | rfl); exacts [AddSubgroup.mem_zmultiples _, c.neg_2 ▸ neg_mem (AddSubgroup.mem_zmultiples _)]⟩
  let B := U H (⊤ : Subring F) (H.wt '' bounded_prime_predicate)
  have bi : ∀ {P : sq_matrix n F → Prop}, P 1 → (∀ b ∈ bounded_prime_predicate, ∀ s, P (x H b s)) → (∀ a b, P a → P b → P (a * b)) → ∀ y ∈ B, P y :=
    fun a b d y => differential_order.induction_on_U a (fun e f ⟨q, r, s⟩ t _ => b e (H.one _ _ s.symm f ▸ r) t) d
  have fiber_norm_scaling : ∀ a ∈ G H A ⊤, ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y' := fun a => differential_order.induction_on_G (P := fun a => ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y')
    (fun u _ y f => (differential_order.T_conjugates_U (differential_order.diagonal_in_full_torus u⁻¹) f).imp fun y' e => ⟨e.1, by
      rw [← one_mul y, ← differential_order.diagonal_inv (H := H) u, mul_assoc _ _ y, e.2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (differential_order.diagonal_inv u), mul_one]⟩)
    (fun a f e s _ y t => ⟨y, t, bi (P := fun y => Commute y (x H a s)) (Commute.one_left _) (fun b q r => by
      have e1 := pa (Pi.single a 1)
      have e2 := pa (Pi.single b 1)
      rw [show π *ᵥ Pi.single a 1 = Pi.single a 1 from ((hA a f).1 e).elim (fun t => t ▸ pi) fun t => t ▸ pj] at e1
      rw [one_le_I_one b q, ad_zero_simultaneous_diagonalization_lie] at e2
      have : Commute (ad H.L k (Pi.single b 1)) (ad H.L k (Pi.single a 1)) := by
        rw [Commute, SemiconjBy, e1, ← mul_assoc, ← (pc _).eq, ← e2, (pc _).eq, mul_assoc, ← e2, mul_zero, zero_mul]
      have := ((Commute.one_right _).add_right (this.smul_right (χ s))).add_right ((this.pow_right 2).smul_right (Ring.inverse 2 * χ s ^ 2))
      refine map_injective χ.injective (show χ.mapMatrix _ = χ.mapMatrix _ from ?_)
      rw [map_mul, map_mul, map_x_component _ γ.two, map_x_component _ γ.two]
      exact ((Commute.one_left _).add_left (this.smul_left _)).add_left ((this.pow_left 2).smul_left _)) (fun _ _ => Commute.mul_left) y t⟩)
    fun a b p q y f => let ⟨s, s1, s2⟩ := p y f; let ⟨t, t1, t2⟩ := q s s1; ⟨t, t1, by rw [← mul_assoc, s2, mul_assoc, t2, mul_assoc]⟩
  have weight_div_mul_left : ∀ {a b s t}, b ∈ G H A ⊤ → s ∈ B → t ∈ B → ∃ r ∈ B, a * s * (b * t) = a * b * r := fun {a b s t} bound_iterated s1 t1 =>
    let ⟨r, r1, r2⟩ := fiber_norm_scaling _ bound_iterated s s1; ⟨_, mul_mem r1 t1, by rw [mul_assoc, ← mul_assoc s, r2]; simp only [mul_assoc]⟩
  have top_level_sigma_equals_base := (Subring.topEquiv (R := F)).symm
  have := top_level_sigma_equals_base.isLocalRing
  obtain ⟨Λ', l1, choice_q_H_pi_bound⟩ : ∃ Λ', g ∈ G H Λ' ⊤ ∧ ∀ b ∈ Finset.univ, H.wt b ≠ 0 → H.wt b ∈ Λ' → b ∈ bounded_prime_predicate ∨ b = i ∨ b = j := by
    generalize (Finset.univ : Finset (Fin n)) = s
    refine Finset.induction_on s ⟨Λ, h1 hg, by simp⟩ fun b s _ ⟨Λ', l1, choice_q_H_pi_bound⟩ => ?_
    by_cases f : H.wt b ≠ 0 → b ∈ bounded_prime_predicate
    · exact ⟨Λ', l1, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun a _ => .inl (f a), choice_q_H_pi_bound⟩⟩
    obtain ⟨f1, f2⟩ := Classical.not_imp.1 f
    obtain ⟨_, _, η, d⟩ := γ.constant_direction_field.sub_module_action_property f1
    have dt : ∀ a, H.wt a ⬝ᵥ ((2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) = 2 * H.wt a ⬝ᵥ η - H.wt i ⬝ᵥ η * H.wt a ⬝ᵥ ν := fun a => by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨d1, d2⟩ := d.extract_witness_from_existential_bounded_field_degree_framework i
    refine ⟨_, special_vectors_and_weights.group_membership_with_weight_condition (ν := (2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) (γ.map top_level_sigma_equals_base.toRingHom) (δ.map top_level_sigma_equals_base.toRingHom) l1 fun q r t => by_contra fun o => t ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ t => .inr ?_, fun a q r t => choice_q_H_pi_bound a q r t.1⟩⟩
    · have := congrFun₂ (cm _ u (by rw [dt, c.two]; ring) fun a t => by rw [dt, z0 c pi a t, z0 d (one_le_two_pow_nat b f1 f2) a t]; simp) q r
      rw [graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_mul, mul_comm] at this
      refine sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (orderOf_dvd_sub_iff_zpow_eq_zpow.2 (Units.ext (mul_right_cancel₀ o this)).symm) ?_)
      have := c.extract_witness_from_existential_bounded_field_degree_framework q; have := c.extract_witness_from_existential_bounded_field_degree_framework r; have := d.extract_witness_from_existential_bounded_field_degree_framework q; have := d.extract_witness_from_existential_bounded_field_degree_framework r
      rw [dt, dt]
      generalize H.wt i ⬝ᵥ η = e at *
      interval_cases e <;> omega
    · have t1 := (dt b).symm.trans (differential_order.membership_characterization_root_group_frobenius.1 t).2
      have := c.extract_witness_from_existential_bounded_field_degree_framework b
      rw [d.two] at t1
      obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ : H.wt b ⬝ᵥ ν = 2 ∧ H.wt i ⬝ᵥ η = 2 ∨ H.wt b ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ η = -2 := by
        generalize H.wt i ⬝ᵥ η = e at *
        interval_cases e <;> omega
      exacts [.inl (γ.constant_direction_field.theta_proportionality c d e1 e2), .inr (γ.constant_direction_field.theta_proportionality c.symm d (by simp [e1]) (by simp [c.neg_2, e2]))]
  obtain ⟨g, a1, y, one_le_y_x, rfl⟩ := differential_order.induction_on_G (P := fun g => ∃ a ∈ G H A ⊤, ∃ y ∈ B, g = a * y)
    (fun t _ => ⟨_, torus_in_group_G (differential_order.diagonal_in_full_torus t), 1, one_mem _, (mul_one _).symm⟩)
    (fun b q r s _ => (choice_q_H_pi_bound b (Finset.mem_univ b) q r).elim (fun f => ⟨1, one_mem _, _, root_elem_in_unipotent q (Set.mem_image_of_mem _ f) trivial, (one_mul _).symm⟩)
      fun f => ⟨_, root_elem_in_group_G q ((hA b q).2 f) trivial, 1, one_mem _, (mul_one _).symm⟩)
    (by rintro _ _ ⟨a, a1, s, s1, rfl⟩ ⟨b, bound_iterated, t, t1, rfl⟩; exact ⟨_, mul_mem a1 bound_iterated, weight_div_mul_left bound_iterated s1 t1⟩) l1
  obtain ⟨w, hw⟩ := γ.two
  rw [map_mul, ← mulVec_mulVec, bi (P := fun y => χ.mapMatrix y *ᵥ v = v) (by rw [map_one, one_mulVec]) (fun b q s => by
    have : ad H.L k (Pi.single b 1) *ᵥ v = 0 := by rw [← predicate_from_base_condition, mulVec_mulVec, ← (pc _).eq, ← pa, one_le_I_one b q, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
    rw [map_x_component _ γ.two]
    simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero, one_mulVec])
    (fun a b p q => by rw [map_mul, ← mulVec_mulVec, q, p]) y one_le_y_x] at boolean_component_weight
  obtain ⟨-, r, r1, s1⟩ := bilinear_rank γ δ c hA shifted_finsupp_construction (S := ⟨⟨{a | a ∈ G H A ⊤ ∧ ∃ y ∈ B, a * y ∈ S}, fun {a b} ⟨a1, s, s1, s2⟩ ⟨bound_iterated, t, t1, t2⟩ =>
      let ⟨r, r1, r2⟩ := weight_div_mul_left (a := a) bound_iterated s1 t1; ⟨mul_mem a1 bound_iterated, r, r1, r2 ▸ mul_mem s2 t2⟩⟩, one_mem _, 1, one_mem _, mul_mem (one_mem S) (one_mem S)⟩)
    (fun _ a => a.1) (fun t a => ⟨torus_in_group_G a, 1, one_mem _, mul_mem (h2 a) (one_mem S)⟩) χ ⟨a1, y, one_le_y_x, hg⟩ v0 boolean_component_weight hz (a / 3)
  obtain ⟨r', -, minimum_exponential_sum_implies_zero_derivative, -⟩ := γ.U_has_inverses r1
  have e := differential_order.product_of_inverses (differential_order.x_mul_neg_x_eq_one γ.tohypothesis_structure_nonzero_weights hi (a / 3)) minimum_exponential_sum_implies_zero_derivative
  have := mul_mem (mul_mem (mul_mem (h2 (differential_order.mem_T ν w)) s1) (h2 (differential_order.mem_T (-ν) w))) (submonoid_inverse_closure s1 e (mul_eq_one_comm.1 e))
  rwa [← mul_assoc (H.nat_poly_bound_growth_bound_predicates ν w), group_element_root_vector_commutation, mul_assoc _ _ r,
    (bi (P := Commute (H.nat_poly_bound_growth_bound_predicates ν w)) (Commute.one_right _) (fun b q s => by
      rw [Commute, SemiconjBy, group_element_root_vector_commutation, z0 c pi b q, _root_.zpow_zero, Units.val_one, one_mul]) (fun _ _ => Commute.mul_right) r r1).eq,
    mul_assoc (x H i _), mul_assoc r, differential_order.mul_inverse_eq_one, mul_one, mul_assoc, ← mul_assoc r, minimum_exponential_sum_implies_zero_derivative, one_mul, γ.x_function_additive_in_second_arg hi, c.two, zpow_ofNat, Units.val_pow_eq_pow_val, hw,
    show (2 : F) ^ 2 * (a / 3) + -(a / 3) = a by have := γ.three.ne_zero; field_simp; ring] at this

structure local_ring_lift_structure (p : ℕ) {W : Type} [CommRing W] [IsLocalRing W] (σ : W →+* W) : Prop where
  hp : p.Prime
  reg : IsRegular (p : W)
  max : maximalIdeal W = .span {(p : W)}
  fr : filtration_structure_module_map_teichmuller_2.Lift p σ
theorem local_lift_construction (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) {p} (e : filtration_structure_module_map_teichmuller_2.Loc p) : local_ring_lift_structure p e.sigma_on_W :=
  let ⟨⟨_, _, a⟩, b, _, c, _⟩ := leaf_2.2 p e
  ⟨e.v.hp.1, b.1, a.trans (congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (by simp)))), c⟩
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
instance eq_locus_is_local_hom : IsLocalHom (σ.eqLocus (.id W)).subtype := ⟨fun a h => let ⟨b, e⟩ := h.exists_right_inv
  IsUnit.of_mul_eq_one ⟨b, h.mul_left_cancel ((congrArg (· * σ b) a.2.symm).trans (by rw [← map_mul]; exact (congrArg σ e).trans ((map_one σ).trans e.symm)))⟩
    (Subtype.ext e)⟩
instance : IsLocalRing (σ.eqLocus (.id W)) := (σ.eqLocus (.id W)).subtype.domain_isLocalRing
theorem local_ring_lift_structure.lift_zmod_equidistribution_approximation (w : local_ring_lift_structure p σ) {a : W} : residue W a = 0 ↔ (p : W) ∣ a := by rw [residue_eq_zero_iff, w.max, Ideal.mem_span_singleton]
theorem local_ring_lift_structure.bounded_factorial_instance (w : local_ring_lift_structure p σ) {c : ℕ} (h : c < p) : IsUnit (c.factorial : σ.eqLocus (.id W)) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField W) (w.hp.coprime_factorial_of_lt h)
  refine isUnit_of_map_unit ((residue W).comp (Subring.subtype _)) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue W) p, w.lift_zmod_equidistribution_approximation.2 dvd_rfl, mul_zero, zero_add, ← map_natCast ((residue W).comp (σ.eqLocus (.id W)).subtype)] at e
theorem local_ring_lift_structure.divisibility_lift_from_elements (w : local_ring_lift_structure p σ) (j : ℕ) {a : σ.eqLocus (.id W)} (h : (p : W) ^ j ∣ a.1) : (p : σ.eqLocus (.id W)) ^ j ∣ a :=
  let ⟨b, e⟩ := h; ⟨⟨b, (w.reg.pow j).left (by simpa [e] using (a.2 : σ a = a))⟩, Subtype.ext (by simpa using e)⟩
theorem local_ring_lift_structure.over_implies [Fact p.Prime] (w : local_ring_lift_structure p σ) : ∃ (ψ : σ.eqLocus (.id W) →+* ZMod p) (χ : ZMod p →+* ResidueField W),
    χ.comp ψ = (residue W).comp (Subring.subtype _) := by
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue W) p).symm.trans (w.lift_zmod_equidistribution_approximation.2 dvd_rfl))
  let χ := ZMod.castHom (dvd_refl p) (ResidueField W)
  let e := RingEquiv.ofBijective χ.rangeRestrict ⟨fun _ _ h => χ.injective (congrArg Subtype.val h), χ.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (((residue W).comp (Subring.subtype _)).codRestrict _ fun a => (bot_le : ⊥ ≤ χ.fieldRange)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (by
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub]
      have := w.fr a
      rw [show σ a = a from a.2] at this
      exact w.lift_zmod_equidistribution_approximation.2 (Ideal.mem_span_singleton.1 this)))), χ,
    RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem fixed_matrix_lifting (γ : unit_separated_ring H (σ.eqLocus (.id W))) (δ : graded_hopf_algebra_structure H (σ.eqLocus (.id W))) {g : sq_matrix n W} (hg : g ∈ G H Λ ⊤) (e : g.map σ = g) :
    ∃ g₀ ∈ G H Λ ⊤, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := by
  have γ' := γ.map (Subring.subtype _)
  obtain ⟨g, rfl⟩ : ∃ g₀, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := ⟨of fun a b => ⟨g a b, congrFun₂ e a b⟩, rfl⟩
  obtain ⟨g', e'⟩ := ((isUnit_iff_isUnit_det g).2 (isUnit_of_map_unit (Subring.subtype _) _ (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 (γ'.G_is_in_domain hg).1))).exists_right_inv
  have s := reflect_injective_algebraic_group_decomposition_3 _ (Subring.subtype_injective _) (γ'.group_G_le_weight_submonoid hg).2
  exact ⟨g, γ.lift δ (residue _) residue_surjective (differential_order.invertibility_preserved_under_submatrix (γ'.group_G_le_weight_submonoid hg).1) e' s (inverse_preserves_centralizer e' s)
    (special_vectors_and_weights.main_height_and_denominator_result ⟨γ.map (residue _), δ.map (residue _)⟩ (ResidueField.map (Subring.subtype _)) (map_matrix_preserves_group (residue W) γ'.two hg)), rfl⟩
theorem map_matrix_in_weight_set (γ : unit_separated_ring H (σ.eqLocus (.id W))) {μ g} (hg : g ∈ G H (weight_ker_subgroup ⊤ μ) ⊤) : (σ.eqLocus (.id W)).subtype.mapMatrix g ∈ pade_approximation_main.galois_fixed_set H μ σ :=
  ⟨map_matrix_preserves_group _ γ.two hg, Matrix.ext fun a b => (g a b).2⟩
theorem submonoid_equality_criterion_algebraic_group_decomposition [IsDomain W] (w : local_ring_lift_structure p σ) (hp : 17 < p) (γ : unit_separated_ring H (σ.eqLocus (.id W))) (δ : graded_hopf_algebra_structure H (σ.eqLocus (.id W))) {μ k} {S : Submonoid (sq_matrix n W)}
    (h1 : ↑S ⊆ pade_approximation_main.galois_fixed_set H μ σ) (h2 : ∀ g ∈ pade_approximation_main.galois_fixed_set H μ σ, pade_approximation_main.has_relatively_compact_range p k g 1 ∨ g ∈ T H ⊤ → g ∈ S) (h3 : ∀ i, H.wt i ≠ 0 → H.wt i ⬝ᵥ μ = 0 → ∃ h ∈ S, ∃ π,
      pade_approximation_main.idempotent_projection_properties H π i ∧ (∀ ν (u : Wˣ), pade_approximation_main.bounded_kernel_set H π i ν → σ u = u → pade_approximation_main.has_relatively_compact_range p 1 (h * H.nat_poly_bound_growth_bound_predicates ν u) (H.nat_poly_bound_growth_bound_predicates ν u * h)) ∧ ∃ (x : W) (v : _),
        IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : W) ∣ (h *ᵥ v - x • v) j) : ↑S = pade_approximation_main.galois_fixed_set H μ σ := by
  have := Fact.mk w.hp
  obtain ⟨ψ, χ, q⟩ := w.over_implies
  let ι := (σ.eqLocus (.id W)).subtype
  have nat_log_eval : Function.Injective (ι.mapMatrix (m := Fin n)) := map_injective (Subring.subtype_injective _)
  have kappa_injective : ∀ a, ψ a = 0 ↔ (p : W) ∣ ι a := fun a => by rw [← w.lift_zmod_equidistribution_approximation, ← map_eq_zero χ]; exact Eq.congr_left (RingHom.congr_fun q a)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have sj := ZMod.ringHom_surjective ψ
  have : IsLocalHom ψ := IsLocalHom.of_surjective ψ sj
  have s1 : S.comap ι.mapMatrix ≤ G H (weight_ker_subgroup ⊤ μ) ⊤ := fun g a => let ⟨_, b, d⟩ := fixed_matrix_lifting γ δ (h1 a).1 (h1 a).2; nat_log_eval d ▸ b
  have s2 : T H ⊤ ≤ S.comap ι.mapMatrix := fun g a => h2 _ (map_matrix_in_weight_set γ (torus_in_group_G a)) (.inr (map_matrix_preserves_torus ι a))
  have cancellation_mod_three := (torus_le_image_under_local_hom ψ sj).trans (Submonoid.monotone_map s2)
  have existence_bound_nat_param : G H (weight_ker_subgroup ⊤ μ) ⊤ ≤ (S.comap ι.mapMatrix).map ψ.mapMatrix := sup_le cancellation_mod_three (upper_monotone_in_level fun i hi b a _ => by
    obtain ⟨h, a1, π, ⟨p1, p2, two_pow_le_ack_three⟩, a2, z, v, integer_matrix_one, ⟨t, total_scale⟩, power_p_minus_one_in_closure, four_vector_interleave⟩ := h3 i hi b.2
    obtain ⟨h, -, rfl⟩ := fixed_matrix_lifting γ δ (h1 a1).1 (h1 a1).2
    have sg : ∀ b, (residue W).mapMatrix π *ᵥ Pi.single b 1 = residue W ∘ (π *ᵥ Pi.single b 1) := fun b => by ext; simp
    have h_witness_44 : ∀ b : Fin n, residue W ∘ Pi.single b 1 = Pi.single b 1 := fun b => by ext; simp [Pi.single_apply, apply_ite (residue W)]
    refine eigenvector_membership_in_submonoid (uniform_diophantine_structural_data.gl2_subgroup_generation p (by omega)) (by rw [hu, Nat.card_eq_fintype_card, ZMod.card_units]; omega) (γ.map ψ) (δ.map ψ) χ (by rintro _ ⟨g, a, rfl⟩; exact map_matrix_preserves_group ψ γ.two (s1 a)) cancellation_mod_three hi (π := (residue W).mapMatrix π)
      (fun y => ?_) (by rw [sg, two_pow_le_ack_three, h_witness_44]) (bounded_prime_predicate := {b | π *ᵥ Pi.single b 1 = 0}) (fun b f => by rw [sg, f]; ext; simp) (fun b f t => ?_) ⟨h, a1, rfl⟩
      (fun ν u f t => ?_) (v := residue W ∘ v) (z := residue W z) (fun f => (total_scale.map (residue W)).ne_zero (congrFun f t)) (by rw [map_matrix_mul_vec_commute, power_p_minus_one_in_closure])
      (funext fun b => ?_) (fun ⟨y, f⟩ => (integer_matrix_one.map (residue W)).ne_zero (by
        rw [map_sub, map_pow, pow_mul, ← f, ← map_pow, ZMod.pow_card_sub_one_eq_one y.ne_zero, map_one, map_one, sub_self])) a
    · obtain ⟨y, rfl⟩ := (residue_surjective (R := W)).comp_left y
      exact map_ad_map (H := H) (residue W) y ▸ (p2 y).map (residue W).mapMatrix
    · obtain ⟨y, d, hd, -, -, d2⟩ := (γ.map ι).at_4
      have c1 := differential_order.vec_single_of_vanishing (g := π) (i := b) (j := b) fun r o => (d2 r b fun u => o (H.one _ _ u.symm f).symm).mul_right_eq_zero.1 (by
        have := congrFun₂ (p2 y).eq r b
        rw [hd, mul_diagonal, diagonal_mul] at this
        linear_combination -this)
      have c2 := congrFun (congrArg (π *ᵥ ·) c1) b
      simp only [mulVec_mulVec, p1, mulVec_smul] at c2
      rw [sg, c1, mul_left_cancel₀ (a := π b b) (fun o => t (show _ = _ by rw [c1, o, zero_smul])) (show π b b * π b b = π b b * 1 by simpa using c2.symm),
        one_smul, h_witness_44]
    · obtain ⟨u, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom ψ sj this u
      have := a2 ν (Units.map (ι : σ.eqLocus (.id W) →* W) u) ⟨f, t⟩ u.1.2
      rw [← phi_map_matrix_commutes, ← map_mul, ← map_mul] at this
      refine (phi_map_matrix_commutes ψ ν u ▸ sub_eq_zero.1 ?_ : ψ.mapMatrix h * H.nat_poly_bound_growth_bound_predicates ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) = H.nat_poly_bound_growth_bound_predicates ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) * ψ.mapMatrix h)
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Matrix.ext fun r o => (kappa_injective _).2 (pow_one (p : W) ▸ Ideal.mem_span_singleton.1 (this r o))
    · rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, q, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds ι, map_matrix_mul_vec_commute]
      exact (sub_eq_zero.1 ((map_sub (residue W) _ _).symm.trans (w.lift_zmod_equidistribution_approximation.2 (four_vector_interleave b)))).trans (map_mul (residue W) z (v b)))
  have iterated_ack_right_bound : ∀ j, ∀ g ∈ G H (weight_ker_subgroup ⊤ μ) ⊤, ∃ s ∈ S.comap ι.mapMatrix, comparison_condition (.span {(p : σ.eqLocus (.id W)) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => exact fun g a => let ⟨s, b, d⟩ := existence_bound_nat_param (map_matrix_preserves_group ψ γ.two a); ⟨s, b, fun r o => Ideal.mem_span_singleton.2 (w.divisibility_lift_from_elements 1 ((pow_one (p : W)).symm ▸
        (kappa_injective _).1 ((map_sub ψ _ _).trans (sub_eq_zero.2 (congrFun₂ d r o).symm))))⟩
    | succ j ih => exact fun g => δ.congruence_lift_step (fun ν g => γ.at_2 δ) w.hp (by omega) (fun u => (u.map ψ).ne_zero (by simp)) s1 s2 j ih
  refine h1.antisymm fun g a0 => ?_
  obtain ⟨g, a, rfl⟩ := fixed_matrix_lifting γ δ a0.1 a0.2
  obtain ⟨s, b, d⟩ := iterated_ack_right_bound k g a
  obtain ⟨s', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := γ.G_has_inverses (s1 b)
  rw [← mul_one g, ← card_le_two_pow_T, ← mul_assoc, map_mul]
  refine mul_mem (h2 _ (map_matrix_in_weight_set γ (mul_mem a bound_iterated)) (.inl fun r o => Ideal.mem_span_singleton.2 ?_)) b
  rw [← map_one ι.mapMatrix, ← map_sub]
  have := map_dvd ι ((pow_dvd_pow _ k.le_succ).trans (Ideal.mem_span_singleton.1
    (congruence_iff_mod_reduction.2 (by rw [map_mul, congruence_iff_mod_reduction.1 d, ← map_mul, k_leq_R_bound]) r o : (g * s' - 1) r o ∈ _)))
  rwa [map_pow, map_natCast] at this
theorem trivial_implication_2 (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) : pade_approximation_main.submonoid_equality_criterion_pade_approximation_main := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.parameterized_level_map
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((local_lift_construction leaf_2 e).bounded_factorial_instance (by omega))
  exact submonoid_equality_criterion_algebraic_group_decomposition (local_lift_construction leaf_2 e) (by omega) γ δ

end almost_complex_lattice_automorphic.algebraic_group_decomposition
