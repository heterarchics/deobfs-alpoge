import Proofs.padic_valuation_ring
import Proofs.adjoint_trace_form

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.structure_idempotent_commutation
open Matrix MvPolynomial IntermediateField
open matrix_degree_bounded (multiplier_structure transpose_2 refined_local_solution_data tale_data_structure transcendental_witness CoefficientData Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {u u' : p_adic_field_data p} {w : transcendental_witness p} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility}

omit hp in
theorem algebraic_preserved_under_ring_hom_to_complex {R : Type} [CommRing R] (f : R →+* ℂ) {r : R} (h : IsAlgebraic ℤ r) : IsAlgebraic ℚ (f r) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom f.toIntAlgHom)
theorem rationals_in_valuation_subring_padic_valuation_ring {e : PowerSeries u.W →+* ℂ} {V : ValuationSubring ℂ} (h : ∀ f, e f ∈ V) (i : (p : ℂ)⁻¹ ∈ V) (q : ℚ) : (q : ℂ) ∈ V := by
  obtain ⟨n, t, ht⟩ := (almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.G.p_irreducible_and_powers_associated u).2 (x := (q.den : u.W)) (Nat.cast_ne_zero.2 q.den_nz)
  have a := congrArg (e.comp PowerSeries.C) ht
  rw [map_mul, map_pow, map_natCast, map_natCast] at a
  rw [Rat.cast_def, ← a, div_eq_mul_inv, mul_inv, ← _root_.inv_pow, ← map_units_inv]
  exact mul_mem (intCast_mem V _) (mul_mem (pow_mem i n) (h _))
theorem bounded_growth_property_transfer {e : PowerSeries u.W →+* ℂ} (h : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1) {s : ℂ →+* ℂ}
    (g : is_p_adic_valuation_cond u e u' s) (f : ∀ a, IsAlgebraic ℚ a → s a = a) : valuation_shift_equivalence u u' := by
  have k : ∀ b : ℤ_[p], IsAlgebraic ℚ (u.j b) → u'.j b = u.j b := fun b a => by
    have t := ring_hom_agreement_on_vanishing_elements (adic_completeness u') (E_ring_hom_W_to_O u') (fun n => dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (b.appr_spec n)))
      ((s.comp ((e.comp PowerSeries.C).comp (E_ring_hom_W_to_O u))).codRestrict u'.W fun _ => (g _).1)
    have c : e (PowerSeries.C (E_ring_hom_W_to_O u b)) = u.j b := (h _ (algebraic_preserved_under_ring_hom_to_complex (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
    exact (congrArg Subtype.val t).symm.trans ((congrArg s c).trans (f _ a))
  intro b a
  rcases le_total ‖b‖ 1 with l | l
  · exact k ⟨b, l⟩ a
  · have := k ⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩ ((map_inv₀ u.j b).symm ▸ a.inv)
    exact inv_injective ((map_inv₀ _ b).symm.trans (this.trans (map_inv₀ _ b)))
def compatible_subring_structure (D : data_bundle_almost_complex_lattice_automorphic) (g : sq_matrix D.n ℤ_[p]) : Prop := ∀ j, ∃ γ ∈ D.tag_of 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])
omit hp in
theorem gamma_in_level3_satisfies_L_property {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) : L.parabolic_automorphism_structure D.L (L.gl_int_to_matrix_R ℂ γ) := by
  induction h using Subgroup.closure_induction with
  | mem γ h => exact L.ad_int_equivariance h.1
  | one => exact fun x => by rw [L.gl_int_to_matrix_R_one, one_mul, mul_one, one_mulVec]
  | mul a b _ _ s t => exact L.gl_int_to_matrix_R_mul (R := ℂ) a b ▸ s.mul t
  | inv a _ s => exact s.action_preserves_membership (L.gl_int_to_matrix_R_inv a).1
variable {S : p_adic_field_data p → (fixed_weight_structure → sq_matrix D.n ℤ_[p]) → sq_matrix D.n ℂ} {Q : MvPolynomial (Fin D.n) ℚ}
theorem matrix_conjugate (hS : is_axiomatic_p_adic_lfun S) (i : ∀ γ ∈ D.tag_of 3, monotone_predicate_le Q (matrix_degree_bounded.map_int_to_rat γ.1)) (q : ℚ_[p]) : ∃ P, ∀ (u : p_adic_field_data p) g y θ, compatible_subring_structure D g → Val C S u y θ →
    ∃ ρ, u.structure_lt_m ∅ ρ ∧ (∀ σ ∈ u.G ∅, ∃ a, structure_special_element_closure_congruence C σ y y a ∧ ∀ b, a * g = g * b → ρ σ = b) ∧ ev u.j P (S u ρ) = aeval θ Q - u.j q := by
  obtain ⟨P, hP⟩ := lam D.L.c (L.ad_L_injective_char_zero (R := ℚ) D.mem) Q q
  refine ⟨P, fun u g y θ c ⟨_, ρ, m, r, e⟩ => ?_⟩
  have k := matrix_condition_complex_embedding u.v.ν u.j (fun a => (u.hj a).2) D.L.c Q g fun k => let ⟨γ, h, d⟩ := c k; ⟨γ.1, fun x => ⟨gamma_in_level3_satisfies_L_property h x, by
    have := i γ h ℂ (algebraMap ℚ ℂ) x
    rwa [show (matrix_degree_bounded.map_int_to_rat γ.1).map (algebraMap ℚ ℂ) = γ.1.map (Int.cast : ℤ → ℂ) by ext; simp] at this⟩, d⟩
  obtain ⟨g, rfl⟩ := (c 1).elim fun _ h => lift_mul_invariance h.2
  have r' : u.structure_lt_m ∅ fun σ => g⁻¹.1 * ρ σ * g.1 := ⟨r.1, by simp [r.2.1], fun σ a τ b => by simp [r.2.2.1 σ a τ b, mul_assoc],
    fun ε h => (r.2.2.2 _ (half_pos h)).imp fun b t => ⟨t.1, fun σ a f i i' => by
      have := small g⁻¹.1 g.1 (half_pos h).le (fun i j => (t.2 σ a f i j).le) i i'
      rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
      exact this.trans_lt (half_lt_self h)⟩⟩
  refine ⟨_, r', fun σ a => ⟨_, m σ a, fun b t => by rw [mul_assoc, t, g.inv_mul_cancel_left]⟩, hP u.j _ _ θ k
    ((g.isUnit.map PadicInt.Coe.ringHom.mapMatrix).map u.j.mapMatrix) ((hS.galois_image_membership u ∅ _ ρ (pos_sqrt_matrix g.1) r' r fun σ _ => ?_).trans
      (congrArg (· * _) e))⟩
  refine (map_mul PadicInt.Coe.ringHom.mapMatrix _ _).symm.trans (.trans (congrArg _ ?_) (map_mul PadicInt.Coe.ringHom.mapMatrix _ _))
  rw [mul_assoc, g.mul_inv_cancel_left]
variable {s : CoefficientData} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem opaque_main_conclusion (symplectic_adjoint_linear_map : commutation_axiom) {g : tale_data_structure C s K N} {x : g.R →+* ℂ} {y E} (o : g.is_pull_family x y E) (V : ValuationSubring ℂ) (m : ∀ r, x r ∈ V.toSubring)
    (t : V.toSubring →+* ℂ) (f : fixes_algebraic_elements t) (q : ∀ q : ℚ, (q : ℂ) ∈ V) : (∃ y' E', g.is_pull_family (t.comp (x.codRestrict _ m)) y' E') ∧
    ∀ y' E', g.is_pull_family (t.comp (x.codRestrict _ m)) y' E' → ∃ c : sq_matrix D.n ℤ_[p], compatible_subring_structure D c ∧ ∀ (σ σ' : fixed_weight_structure) a a', (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (t z) = t z') → structure_special_element_closure_congruence C σ y y a → structure_special_element_closure_congruence C σ' y' y' a' → a' * c = c * a :=
  ⟨(g.all _).2 fun a => (f ⟨_, m _⟩ (algebraic_preserved_under_ring_hom_to_complex (x.comp g.o) a.isIntegral.isAlgebraic)).trans ((g.all x).1 ⟨y, E, o⟩ a),
    fun y' _ o' => symplectic_adjoint_linear_map D C p V t y y' g.i (fun j => ⟨_, m (g.f j)⟩) f q (ring_hom_condition_decomposition o).1 (ring_hom_condition_decomposition o').1 fun j =>
      ⟨((g.fr _ _ _ o).2.2.1 j).symm, ((g.fr _ _ _ o').2.2.1 j).symm⟩⟩
variable {𝒢 : Set (tale_data_structure C s K N)} {𝔱 : nat_le_mul_class D.n} {𝒜 : Set (refined_local_solution_data w C s 3)}
theorem good_data_structure_padic_valuation_ring.perturbed_matrix (A : good_data_structure_padic_valuation_ring 𝒢 𝔱 𝒜) (nat_poly_bound_growth_bound_predicates : product_dimension_structure u w) (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) (final_classification : base_axioms) (etale_lifting_implies_lifting_axiom : lifting_axiom) (rep : existence_axiom) (symplectic_adjoint_linear_map : commutation_axiom) (hS : is_axiomatic_p_adic_lfun S)
    (i : ∀ γ ∈ D.tag_of 3, monotone_predicate_le Q (matrix_degree_bounded.map_int_to_rat γ.1)) {α : ℤ_[p]} (X : bound_predicate C S Q (u.j α)) {b} (hb : b ∈ 𝒜) {i₀ f₀} (c₀ : matrix_degree_bounded.total_variable_type b i₀ f₀)
    {e O} (ar : is_good_embedding_p_adic_galois_framework u e O) {V : ValuationSubring ℂ} (l : O ≤ V.toSubring) {t : V.toSubring →+* ℂ} (amf_construction : fixes_algebraic_elements t)
    (cartan_element_bracket_action : ∀ f (a : V.toSubring), a.1 = e f → t a = (PowerSeries.constantCoeff f : u.W).1)
    (hV : ∀ a, a ∈ V ↔ ∃ b c : O, t (Subring.inclusion l c) ≠ 0 ∧ a * c = b) {q : ℚ_[p]}
    (hq : ∀ (u' : p_adic_field_data p) s' (x : b.R →+* u'.W) q', is_p_adic_valuation_cond u e u' s' → valuation_shift_equivalence u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) →
      NonnegMulHom C S Q u' (fun l => x (f₀ l)) q' → q' = u'.j q) {y θ} (alg_independent_y : matrix_degree_bounded.has_good_index w C y) (v : Val C S u y θ) : aeval θ Q = u.j q := by
  obtain ⟨a, ha, g, -, j, x, E, e2_product_positive, o⟩ := A.neighborhood_property_conclusion y alg_independent_y
  have img_of_X : ∀ r, (x r : ℂ) ∈ u.W := fun r => (u.hW _).2 ⟨(X.embed_single_coord u _).1 fun σ h => congrArg Subtype.val (DFunLike.congr_fun
    (A.span_implies ha e2_product_positive.restrict_upper o (σ.restrict w.V w.V fun z => by rw [nat_poly_bound_growth_bound_predicates, nat_poly_bound_growth_bound_predicates, h.1]).toRingHom (fun z => (p_adic_galois_framework.A.lower_tail_sup nat_poly_bound_growth_bound_predicates).2 (by
      obtain ⟨c, m, n⟩ := u.div_p_in_V.2 z ((nat_poly_bound_growth_bound_predicates _).1 z.2)
      have := u.v.le_add_dup (z - c) (-σ (z - c))
      rw [AbsoluteValue.map_neg, h.1, max_self, map_sub, h.2.1 c m, neg_sub, sub_add_sub_cancel] at this
      exact this.trans_lt n)) fun l => Subtype.ext (h.2.1 _ ((congrArg (· ∈ u.K) ((e2_product_positive.restrict_upper x y E o).2 l)).mpr (v.1.2.2 _ _)))) r), (nat_poly_bound_growth_bound_predicates _).1 (x r).2⟩
  obtain ⟨F, ackermann_13, hF⟩ := (etale_lifting_implies_lifting_axiom p u w nat_poly_bound_growth_bound_predicates _ a.R a.t ⟨a.list_to_fin_function, a.exists_compl_x⟩ (A.dom a ha) a.etale_and_subring).2 ((w.V.subtype.comp x).codRestrict u.W img_of_X)
  have eval_at_point_derivation_wronskian_galois_invariance : ∀ f, e f ∈ V.toSubring := fun f => l ((ar.int _).2 (isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range))))
  have idempotent_commutes_with_a : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1 := fun f h =>
    (amf_construction ⟨_, eval_at_point_derivation_wronskian_galois_invariance f⟩ h).symm.trans (cartan_element_bracket_action f _ rfl)
  have x0 : t.comp (((e.comp F).comp j).codRestrict _ fun _ => eval_at_point_derivation_wronskian_galois_invariance _) = w.V.subtype.comp (x.comp j) := RingHom.ext fun r =>
    (cartan_element_bracket_action (F (j r)) _ rfl).trans (congrArg Subtype.val (DFunLike.congr_fun ackermann_13 (j r)))
  obtain ⟨E₀, orthogonal_pair_l⟩ := e2_product_positive x y E o
  obtain ⟨y₁, E₁, o₁⟩ := (g.all ((e.comp F).comp j)).2 fun c => (amf_construction ⟨_, eval_at_point_derivation_wronskian_galois_invariance _⟩ (algebraic_preserved_under_ring_hom_to_complex (((e.comp F).comp j).comp g.o)
    c.isIntegral.isAlgebraic)).symm.trans ((DFunLike.congr_fun x0 (g.o c)).trans ((g.all _).1 ⟨y, E₀, orthogonal_pair_l⟩ c))
  let 𝔽 : Subfield ℂ := ⨅ σ : fixing_group e, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
  have mF : ∀ z, z ∈ 𝔽 ↔ ∀ σ ∈ fixing_group e, σ z = z := fun z => Subfield.mem_iInf.trans Subtype.forall
  have lift_upper_half_plane : ∀ f, e f ∈ 𝔽 := fun f => (mF _).2 fun σ h => h f
  have sF : {σ : fixed_weight_structure | ∀ z ∈ 𝔽, σ z = z} = fixing_group e := Set.ext fun σ => ⟨fun h f => h _ (lift_upper_half_plane f), fun h z m => (mF z).1 m σ h⟩
  have int_weight_to_lie : e (PowerSeries.C (E_ring_hom_W_to_O u α)) = u.j α := (idempotent_commutes_with_a _ (algebraic_preserved_under_ring_hom_to_complex (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 X.al)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
  obtain ⟨ρ, sub_scaled, h_rho_witness⟩ := (rep D C p).2.2 𝔽 y₁ ⟨(ring_hom_condition_decomposition o₁).1, X.main_bounded_result _ (int_weight_to_lie ▸ lift_upper_half_plane _), fun k k' => by
    have := (ring_hom_implies_eigenvector o₁).bounded_div_instance k' k
    rw [scaling_factor_existence] at this
    rw [this]; exact div_mem (lift_upper_half_plane _) (lift_upper_half_plane _)⟩
  rw [sF] at h_rho_witness
  replace sub_scaled : ∀ σ ∈ fixing_group e, structure_special_element_closure_congruence C σ y₁ y₁ (ρ σ) := fun σ h => sub_scaled σ (sF.ge h)
  obtain ⟨P, hP⟩ := matrix_conjugate (C := C) hS i q
  obtain ⟨c, cc, hc⟩ := (opaque_main_conclusion (p := p) symplectic_adjoint_linear_map o₁ V (fun _ => eval_at_point_derivation_wronskian_galois_invariance _) t amf_construction fun r => (hV r).2 ⟨r.num, r.den, by
    rw [map_natCast, map_natCast]; exact Nat.cast_ne_zero.2 r.den_nz, by
      rw [SubringClass.coe_natCast, SubringClass.coe_intCast]; exact_mod_cast r.mul_den_eq_num⟩).2 y E₀ (x0.symm ▸ orthogonal_pair_l)
  obtain ⟨ρ₀, r₀, m₀, e₀⟩ := hP u c y θ cc v
  rw [← sub_eq_zero, ← e₀]
  refine hS.perturbed_matrix u e O (t.comp (Subring.inclusion l)) ρ ρ₀ P ar ⟨h_rho_witness.1, h_rho_witness.2.1, fun ε h => (h_rho_witness.2.2 ε h).imp fun _ h => ⟨trivial, h.2⟩⟩
    (fun V' m pi σ h n => ?_) (fun f a h => cartan_element_bracket_action f _ h) r₀ (fun σ h σ' h' k => ?_) fun u' s' ρ' g' r' k' => ?_
  · obtain ⟨t', ft', z⟩ := final_classification.2.2.2 V' (rationals_in_valuation_subring_padic_valuation_ring m pi)
    obtain ⟨⟨y', E', o'⟩, H⟩ := opaque_main_conclusion (p := p) symplectic_adjoint_linear_map o₁ V' (fun _ => m _) t' ft' (rationals_in_valuation_subring_padic_valuation_ring m pi)
    obtain ⟨c, cc, hc⟩ := H y' E' o'
    have := hc σ (RingEquiv.refl ℂ) _ 1 (lift_matrix_invariance V' n) (fun a a' q => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((z (a' - a)).2
      (by rw [AddSubgroupClass.coe_sub, ← q]; exact n _ a.2)))).symm) (sub_scaled σ h) ⟨fun _ => 1, (C.one y' (ring_hom_condition_decomposition o').1 _ _).2
        ⟨1, one_mem _, by simp [multiplicative_action_instance], fun _ _ _ _ => by simp⟩, fun _ k k' => by
          by_cases d : k = k' <;> simp [one_apply, d]⟩
    exact ((cc 1).elim fun _ h => lift_mul_invariance h.2).mul_left_cancel (by rw [← this, one_mul, mul_one])
  · obtain ⟨a', m', z⟩ := m₀ σ' h'
    have fx : ∀ a ∈ e.range, σ a = a := fun _ ⟨f, q⟩ => q ▸ h f
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := valuation_and_integral_extension_property l t hV (fun a m => (ar.int _).2 (valuation_implies _ fx ((ar.int _).1 m)))
      (fun a m => (ar.int _).2 (valuation_implies _ (fun a m => σ.symm_apply_eq.2 (fx a m).symm) ((ar.int _).1 m))) k
    exact z _ (hc σ σ' _ _ matrix_right_inverse matrix_left_inverse (sub_scaled σ h) m')
  obtain ⟨τ, hτ⟩ := final_classification.2.2.1 s'
  obtain ⟨sum_problem_instance_parameters, iso⟩ := (final_classification.2.1 p u').1 τ
  obtain ⟨s₂, rfl⟩ : ∃ s₂ : ℂ →+* ℂ, s' = τ.toRingHom.comp s₂ := ⟨τ.symm.toRingHom.comp s', RingHom.ext fun a => by simp⟩
  have f₂ : ∀ a, IsAlgebraic ℚ a → s₂ a = a := fun a h => τ.injective (hτ a h).symm
  have g₂ : is_p_adic_valuation_cond u e sum_problem_instance_parameters s₂ := fun f => by
    rw [sum_problem_instance_parameters.hW, ← iso.1, ← iso.2, ← u'.hW]; exact g' f
  have component_x := bounded_growth_property_transfer idempotent_commutes_with_a g₂ f₂
  obtain ⟨w₂, p₂, -⟩ := (final_classification.2.1 p sum_problem_instance_parameters).2
  obtain ⟨real_span_lie⟩ := quotient_equiv_residue_field p₂
  haveI := is_alg_closed_of w₂.V
  obtain ⟨x₂, i₂, q₂⟩ := A.map_submodule_by_linear ha fixed_point_neighborhood_convergence hb e2_product_positive.restrict_upper c₀ (adic_completeness sum_problem_instance_parameters) real_span_lie (((s₂.comp e).comp F).codRestrict sum_problem_instance_parameters.W fun _ => (g₂ _).1)
    fun r d => hF r ((g₂ _).2.1 ((w_of_EE_identity sum_problem_instance_parameters).1 d))
  obtain ⟨⟨y₂, E₂, o₂⟩, H⟩ := opaque_main_conclusion (p := p) symplectic_adjoint_linear_map o₁ ⊤ (fun _ => trivial) (s₂.comp (Subring.subtype _)) (fun a => f₂ a) fun _ => trivial
  obtain ⟨c₂, h_c2_exists, hc₂⟩ := H y₂ E₂ o₂
  have pt : triplet_structure C y₂ fun l => x₂ (f₀ l) := (ring_hom_implies_eigenvector o₂).submatrix_2 fun l => congrArg Subtype.val (q₂ l)
  obtain ⟨θ₂, v₂⟩ := X.val (u := sum_problem_instance_parameters) (component_x _ X.al ▸ (sum_problem_instance_parameters.hj _).1) pt fun l => ((sum_problem_instance_parameters.hW _).1 (x₂ _).2).1
  obtain ⟨ρ₂, r₂, m₂, e₂⟩ := hP sum_problem_instance_parameters c₂ y₂ θ₂ h_c2_exists v₂
  rw [hq sum_problem_instance_parameters s₂ x₂ _ g₂ component_x i₂ ⟨y₂, θ₂, pt, v₂, rfl⟩, sub_self] at e₂
  rw [hS.nat sum_problem_instance_parameters u' τ.toRingHom ∅ ∅ ρ₂ ρ' iso.1 (fun a => (iso.2 a).2) r₂ r' fun σ₂ h₂ σ' h' k => ?_,
    ← show τ.toRingHom.comp sum_problem_instance_parameters.j = u'.j from RingHom.ext fun b => p_adic_galois_framework.A.valuation_preserving_ring_hom_agrees_on_j sum_problem_instance_parameters u' τ.toRingHom iso.1 b]
  · exact (hom_eval₂ P sum_problem_instance_parameters.j τ.toRingHom _).symm.trans ((congrArg _ e₂).trans (map_zero _))
  have fx : ∀ f, σ₂ (s₂ (e f)) = s₂ (e f) := fun f => h₂.2.1 _ ((sum_problem_instance_parameters.hW _).1 (g₂ f).1).1
  obtain ⟨σ, hσ⟩ := teichmuller_downward s₂ e.range ar.alg σ₂ fun _ ⟨f, q⟩ => q ▸ fx f
  have h : σ ∈ fixing_group e := fun f => s₂.injective ((hσ _).trans (fx f))
  obtain ⟨a', m', z⟩ := m₂ σ₂ h₂
  exact (k' σ h σ' h' fun a a' q => k ⟨s₂ a, trivial⟩ ⟨s₂ a', trivial⟩ ((hσ a).symm.trans (congrArg s₂ q))).trans
    (z _ (hc₂ σ σ₂ _ _ (fun _ => Iff.rfl) (fun a a' q => (hσ a).symm.trans (congrArg s₂ q)) (sub_scaled σ h) m')).symm
omit hp in
theorem derivation_image (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) (aut : matrix_quadratic_form_bounds.F.structural_axioms) (fn : homomorphism_compatibility) (good : expressible_by_small_shifted_circuit.base_data_existence_prop) (stratified_image_dimension_bound : is_p_adic_int_cond) (final_classification : base_axioms) (main_result_14 : power_series_axiom) (main_result_valuation_subring_residue_3 : approximation_axiom)
    (etale_lifting_implies_lifting_axiom : lifting_axiom) (rep : existence_axiom) (inr : invariance_axiom) (symplectic_adjoint_linear_map : commutation_axiom) (co_exp_ad_eq_xi : period_axiom) (S : zeta_measure_structure) (env : filtration_structure_module_map_teichmuller_2.uniform_liftability S) : stability_implies_membership S := fun D ite_choice => by
  obtain ⟨G, c, ζ, al, ev⟩ := env D ite_choice
  obtain ⟨ad, cn, -⟩ := G.tower_one_lower_bound
  have le : D.minimal_sub_object D.y₀ ≤ G.𝔱 := sInf_le ad.2
  obtain ⟨k, ⟨-, fd, power_p_minus_one_in_closure, rk⟩, -⟩ := (good D (S.C D)).2 D.y₀ ⟨ad.1, Submodule.span_eq_bot.2 fun _ ⟨x, m, x', m', e⟩ =>
    e.trans ((cn x).1 (le m) x' (le m'))⟩
  haveI := G.eq_on_X_from_aeq.2.2.2.fin.2.1
  haveI := adjoin.finiteDimensional al.isIntegral
  obtain ⟨z, integer_matrix_one, total_scale⟩ := p_adic_galois_framework.A.algebraic_fixed_point (k ⊔ (G.K₁ ⊔ ℚ⟮ζ⟯))
  refine ⟨c + 2, z, integer_matrix_one, fun p hp u w good_parameters_condition Q y y' θ θ' hc cp hz nat_poly_bound_growth_bound_predicates hS hQ i i' v v' => ?_⟩
  have hK := fun a (h : a ∈ G.K₁ ⊔ ℚ⟮ζ⟯) => total_scale u.j.fieldRange hz a ((le_sup_right : _ ≤ k ⊔ _) h)
  obtain ⟨e, e1, rfl⟩ := ev p u.v (by omega) cp (by
    obtain ⟨b, rfl⟩ := hK ζ ((le_sup_right : _ ≤ G.K₁ ⊔ _) (mem_adjoin_simple_self ℚ ζ))
    exact p_adic_galois_framework.A.valuation_preserving_ring_hom_agrees_on_j u u u.v.σ.toRingHom (fun a => (u.v.fr a).1) b)
  obtain rfl : w = e.w := by
    have : w.V = e.w.V := ValuationSubring.ext _ _ fun x => (nat_poly_bound_growth_bound_predicates x).trans (e1 ▸ (e.valuation_power_set_bound x).symm)
    generalize e.w = w' at this
    cases w; cases w'; cases this; rfl
  obtain ⟨α, a1, a2⟩ : ∃ α : ℤ_[p], IsAlgebraic ℚ (u.j α) ∧ ∀ F : Subfield ℂ, u.j α ∈ F → z ∈ F := by
    obtain ⟨b, rfl⟩ := hz
    rcases le_total ‖b‖ 1 with l | l
    · exact ⟨⟨b, l⟩, integer_matrix_one, fun _ => id⟩
    · exact ⟨⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩, (map_inv₀ u.j b).symm ▸ integer_matrix_one.inv,
        fun F h => inv_mem_iff.1 (map_inv₀ u.j b ▸ h)⟩
  have a3 := fun F h a (m : a ∈ k) => total_scale F (a2 F h) a ((le_sup_left : k ≤ _) m)
  obtain ⟨n1, shift_two⟩ := inr D (S.C D) p
  obtain ⟨shift_two, degree_triple⟩ := shift_two _ _ ad cn
  obtain ⟨m0, m1⟩ := co_exp_ad_eq_xi D (S.C D) p good_parameters_condition hS
  have X : bound_predicate (S.C D) good_parameters_condition Q (u.j α) := ⟨a1, fun F h => a3 F h _ power_p_minus_one_in_closure, fun τ y y' v h m => by
    obtain ⟨a, k, -⟩ := (rep D (S.C D) p).1 τ y y' v m
    obtain ⟨i, n⟩ := Function.ne_iff.1 (((S.C D).base 3 three_pos dvd_rfl).1.model.ne _ ad.1)
    have f := a3 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h
    obtain ⟨v₀, m₀⟩ := (triplet_structure.of_exists_and_bound ad.1 n).fixed_element_existence (triplet_structure.of_exists_and_bound ad.1 n) (f _ power_p_minus_one_in_closure) fun j => f _ (rk j i)
    exact ⟨a, k, ((rep D (S.C D) p).2.1 τ y y' a k).1.map PadicInt.Coe.ringHom.mapMatrix, degree_triple τ v₀ y y' a m₀ k⟩,
    m0, (m1 Q hQ).1, (m1 Q hQ).2.1, (m1 Q hQ).2.2, fun u a => stratified_image_dimension_bound p u a (by omega)⟩
  have A := gcd_variant_eq_1 fixed_point_neighborhood_convergence e fun a ha x => ((etale_lifting_implies_lifting_axiom p u _ nat_poly_bound_growth_bound_predicates _ a.R a.t ⟨a.list_to_fin_function, a.exists_compl_x⟩ (e.full_system_cond.phi _ a ha).1 a.etale_and_subring).1 x).imp fun _ => And.right
  obtain ⟨b, hb, g, -, ι, φ, δ, n, e2_product_positive, p_lifts_to_ring, hk, fx, col_defect_vanishes⟩ := A.ord
  obtain ⟨f, O, V, l, t, ar, amf_construction, cartan_element_bracket_action, hV⟩ := main_result_14 p u
  obtain ⟨q, hq⟩ := A.teichm_ller_lift nat_poly_bound_growth_bound_predicates (fun a h => hK a ((le_sup_left : _ ≤ _ ⊔ ℚ⟮ζ⟯) h)) hb e2_product_positive aut etale_lifting_implies_lifting_axiom fn X p_lifts_to_ring hk (shift_two δ ⟨hk.2.2.elim fun β h =>
    (rank_of_isUnit δ (IsUnit.of_mul_eq_one β h.2.2.1)).trans (Fintype.card_fin _), rfl, hk.2.1⟩ fx) col_defect_vanishes main_result_valuation_subring_residue_3 f
  have := fun y θ => A.perturbed_matrix nat_poly_bound_growth_bound_predicates fixed_point_neighborhood_convergence final_classification etale_lifting_implies_lifting_axiom rep symplectic_adjoint_linear_map hS (fun γ h => n1 γ h Q hQ) X hb e2_product_positive.restrict_upper ar l amf_construction cartan_element_bracket_action hV hq (y := y) (θ := θ)
  exact (this y' θ' i' v').trans (this y θ i v).symm

end almost_complex_lattice_automorphic.p_adic_galois_framework.structure_idempotent_commutation
