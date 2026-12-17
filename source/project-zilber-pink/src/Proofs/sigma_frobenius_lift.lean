import Proofs.p_adic_group_monotone
import Proofs.algebraic_group_lie_torus

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix K A MvPowerSeries
open filtration_structure_filtration_weight_decomposition (map_weight_support_and_adic_conditions_3 action_inverse_id bounded_det_F bounded_mul_F one_weight_support_and_adic_conditions quotient_ker_map_first inv_map_ring_hom map_weight_support_and_adic_conditions_4)
open modulus_exponent_shifted (hensel_lift_structure ideal_relation_map taylor_eval_irrelevant_extra_data ideal_pp_map teichmuller_lift_p_odd_prime lift_trivial_congruence lift_existence_hensel_lift_isometry_admissibility_2)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p M N L L' : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {y y' z z' : vec_2 D.n ℝ} {α β : sq_matrix D.n ℚ}
  {u u' v v' κ : sq_matrix D.n (contraction_like_map p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : refined_local_solution_data e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
theorem composition_map_relation_preservation (h3 : 3 < p) (l : 3 ∣ L) {c : refined_local_solution_data e.w 𝒞 e.s L'} {η g x E} (o : matrix_degree_bounded.Over a c η g 1) (h : a.is_pull_family x y E) :
    c.is_pull_family (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E₁, E', h1, h2, q⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, one_integral_extension_automorphism, Matrix.mul_one, ← unique_idempotent_eigenvalue_bounds h3 l h h1] at q
  rwa [hom_identity_action, q] at h2
theorem sigma_is_unit : e.w.near_frobenius_condition e.v.σ := fun x m => e.toLoc.lower_tail_sup.2 ((e.v.fr x).2 ((e.valuation_power_set_bound x).1 m))
variable (τ' ι u) in
structure structure_equiv_lift : Prop where
  m : a ∈ e.𝒜 L ∧ b ∈ e.𝒜 L
  u0 : ∃ y y', is_admissible_triple_idempotent_eigenvalue_bounds 𝒞 y y' u e.v.σ
  t : ∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c
  Φ : ∀ φ φ', matrix_degree_bounded.Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (e.Φ b φ').map ι = e.Φ a φ
  on : ∀ x y E y' v, a.is_pull_family x y E → is_admissible_triple_idempotent_eigenvalue_bounds 𝒞 y y' v e.v.σ → p_adic_approximation_p_adic_valuation_galois_2 L v u → ∃ E', b.is_pull_family ((τ'.comp x).comp ι.toRingHom) y' E' ∧
    ∃ c ∈ e.𝒜 3, ∃ z, c.is_pull_family z y E ∧ c.is_pull_family (τ'.comp z) y' E'
theorem C_map_sigma_commute (g : sq_matrix e.s.N e.K) : (e.C g).map e.v.σ = e.C (g.map e.σ) := Matrix.ext fun _ _ => (e.hK.1 _).symm
theorem map_sigma_commute (b h : sq_matrix e.s.N e.K) : (e.iterated_twist b N h).map e.σ = e.iterated_twist (b.map e.σ) N (h.map e.σ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.iterated_twist, Loc.iterated_twist, Matrix.map_mul, ih]
theorem G_set_map_sigma_closed {Λ S} (s : S = ⊤ ∨ S = e.W.toSubring) {g : sq_matrix e.s.N e.K} (h : g ∈ algebraic_group_decomposition.G e.H Λ S) : g.map e.σ ∈ algebraic_group_decomposition.G e.H Λ S :=
  group_mem_map_ring_hom two_ne_zero.isUnit e.σ.toRingHom (by
    rcases s with rfl | rfl
    exacts [fun _ _ => trivial, fun a h => (e.sigma_on_W ⟨a, h⟩).2]) le_rfl h
theorem map_sigma_preserved_p_adic_approximation_main_2 {Λ b h G} (w : e.unit_congruence_pair Λ b h G) : e.unit_congruence_pair Λ (b.map e.σ) (h.map e.σ) (G.map e.sigma_on_W) := ⟨G_set_map_sigma_closed (.inl rfl) w.1, map_preservation_p_adic_approximation_main_3 w.2.1 _, by
  have := congrArg (·.map e.σ.toRingHom) w.2.2
  simp only [Matrix.map_mul, smul_map_commute, map_natCast] at this
  exact this⟩
theorem val_comp_sigma_eq {j : e.W →+* A} {s : A →+* A} {σ : e.W →+* e.W} (c : (s.comp j).comp σ = j) (x x' Γ) (f : filtration_structure_module_map_teichmuller_2.projection_pair_data e b b') :
    s (val e a a' j x x' Γ (MvPolynomial.rename (Sum.map ι (Sum.map ι' id)) (MvPolynomial.map σ f))) =
      val e b b' j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) f := by
  rw [val, val, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, c]
  exact congrArg (MvPolynomial.eval₂ j · f) (funext (by rintro (_ | _ | _) <;> rfl))
theorem map_sigma_preserved_p_adic_approximation_main_3 (embed_to_r_vector : power_series_ring_properties) (bij : Function.Bijective e.sigma_on_W) {r : PerfectoidData e.toLoc} {Λ b h h' G G' Γ} (o : iterated_pair_data e.toLoc r Λ N b h h' G G' Γ) :
    iterated_pair_data e.toLoc r Λ N (b.map e.σ) (h.map e.σ) (h'.map e.σ) (G.map (MvPowerSeries.map e.sigma_on_W)) (G'.map (MvPowerSeries.map e.sigma_on_W))
      (Γ.map (MvPowerSeries.map e.sigma_on_W)) := by
  obtain ⟨G₀, G₀', γ, w, w', q, pr, ⟨g₀, α, α', β, β', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩, n, n'⟩ := o
  have c := cons_bit embed_to_r_vector hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1
  generalize hs : MvPowerSeries.map e.sigma_on_W = s at c ⊢
  have floor_scaled_decay : ∀ g : sq_matrix e.s.N e.W, (g.map e.sigma_on_W).map C = (g.map C).map s := fun g => by
    rw [← hs]; exact Matrix.ext fun i j => (map_C e.sigma_on_W (g i j)).symm
  have hh : ∀ {G : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)}, (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ (G.map s) → (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ G := fun {G} d => by
    have := map_dvd (MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom) (dvd_trans d (dvd_of_eq
      (show restricted_submatrix_determinant e.H e.μ (G.map s) = s (restricted_submatrix_determinant e.H e.μ G) from (s.map_det _).symm)))
    rwa [map_natCast, ← hs, show ∀ f, MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom (MvPowerSeries.map e.sigma_on_W f) = f
      from fun f => MvPowerSeries.ext fun i => (RingEquiv.ofBijective _ bij).symm_apply_apply _] at this
  have k : ∀ k ∈ ({α, α', β, β'} : Set _), weight_condition_and_lattice_diff e.H Λ (k.map s) ∧ (k.map s).map constantCoeff = 1 := fun k m =>
    ⟨map_weight_support_and_adic_conditions_3 (a2 k m).1 s, by rw [← identity_map_ofReal e.sigma_on_W, ← (a2 k m).2, ← hs]; rfl⟩
  refine ⟨_, _, γ.map e.sigma_on_W, map_sigma_preserved_p_adic_approximation_main_2 w, map_sigma_preserved_p_adic_approximation_main_2 w', ?_, ⟨⟨map_preservation_p_adic_approximation_main_3 pr.wn.1 _, map_preservation_p_adic_approximation_main_3 pr.wn.2 _⟩, matrix_condition_map_ring_hom pr.up _, phi_galois_ring_map_compat pr.mapped_G_satisfies_condition _ rfl⟩,
    ⟨g₀.map e.sigma_on_W, α.map s, α'.map s, β.map s, β'.map s, by rw [a1, Matrix.map_mul, map_weight_support_and_adic_conditions_4], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun d => n (hh d), fun d => n' (hh d)⟩
  · have := congrArg (·.map e.σ.toRingHom) q
    simp only [Matrix.map_mul, smul_map_commute, map_natCast, map_pow] at this
    exact this
  · rintro _ (rfl | rfl | rfl | rfl) <;> exact k _ (by simp)
  · rw [floor_scaled_decay, ← Matrix.map_mul, a3, Matrix.map_mul]
  · rw [floor_scaled_decay, ← map_weight_support_and_adic_conditions_4 s, ← Matrix.map_mul, ← Matrix.map_mul, a_le_t_minus_invR_times_J_with_Q, Matrix.map_mul (L := _ * _)]
  · rw [ackermann_bound_by_A, floor_scaled_decay, factorial_power_bound_inductive_growth_and_conjugacy_bounds s c, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_weight_support_and_adic_conditions_4, inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 (a2 β (by simp)).1 _))]
  · rw [floor_scaled_decay, ← Matrix.map_mul, iterate_ack_four_le_ack_six, Matrix.map_mul]
  · rw [floor_scaled_decay, a7, Matrix.map_mul]
section
variable (K : hensel_lift_structure p e.H e.μ ⊤) (T : structure_equiv_lift u τ' ι)
include T
theorem structure_equiv_lift.shifted_value (φ φ' i) : derivation_compatibility_condition_p_adic_valuation_galois_2 e.H (e.prod_pow_units a φ) (e.prod_pow_units b φ') (a.d i) (.id _) ι.toRingHom (1 : sq_matrix _ _)⁻¹ := by
  rw [derivation_compatibility_condition_p_adic_valuation_galois_2, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : sq_matrix _ a.R).map (a.d i) = 0 from Matrix.ext fun k l => by
    rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (T.t j).1.symm (funext fun c => ((T.t j).2 c).symm))
include K
theorem structure_equiv_lift.transfer_relation_c (P : p_adic_complete_regular p A) {x x' Y} (h : ideal_congruence_condition a (Ideal.span {(p : A)}) x x' Y) :
    ideal_congruence_condition b (Ideal.span {(p : A)}) (x.comp ι.toRingHom) (x'.comp ι.toRingHom) Y := fun φ₀ => by
  obtain ⟨φ, l⟩ := lift_existence_hensel_lift_isometry_admissibility_2 e T.m.1
  obtain ⟨φ', l'⟩ := lift_existence_hensel_lift_isometry_admissibility_2 e T.m.2
  have := pull K (lift_trivial_congruence e T.m.1 l) K (lift_trivial_congruence e T.m.2 l') one_weight_support_and_adic_conditions (T.shifted_value φ φ') (teichmuller_lift_p_odd_prime K.hp.1 K.hp.2 P) (h φ).1 (h φ)
  rw [identity_map_ofReal, identity_map_ofReal, inv_one, Matrix.one_mul, Matrix.mul_one] at this
  exact taylor_eval_irrelevant_extra_data this _ _
theorem structure_equiv_lift.height_bind_le (P : p_adic_complete_regular p A) {φ : A →+* A} (l : Lift p φ) {G x k} (h : lift_approximation_property a φ G x k) : lift_approximation_property b φ G (x.comp ι.toRingHom) k := by
  obtain ⟨φ₀, l₀, h⟩ := h
  have q : ∀ f, ι (((ι.symm.toRingHom.comp φ₀).comp ι.toRingHom) f) = φ₀ (ι f) := fun f => ι.apply_symm_apply _
  generalize (ι.symm.toRingHom.comp φ₀).comp ι.toRingHom = φ' at q
  have l' : matrix_degree_bounded.Lift b φ' := fun f => by
    have := ideal_pp_map ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l₀ (ι f)))
    rwa [← q, ← map_pow, ← map_sub, show ∀ f, ι.symm.toRingHom (ι f) = f from ι.symm_apply_apply] at this
  have o := lift_trivial_congruence e T.m.1 l₀
  have := transfer_condition_along_lift K o K (lift_trivial_congruence e T.m.2 l') one_weight_support_and_adic_conditions (T.shifted_value φ₀ φ') modulus_exponent_shifted.one_satisfies_congruence ⟨1, (show ι.toRingHom.comp φ' = φ₀.comp ι.toRingHom from RingHom.ext q) ▸
    K.one_2 (lift_trivial_congruence e T.m.2 l') (teichmuller_lift_p_odd_prime K.hp.1 K.hp.2 o.pad.1) _, ((Matrix.one_mul _).trans (T.Φ φ₀ φ' l₀ q)).symm⟩
    ((Matrix.mul_one _).trans (by rw [identity_map_ofReal, Matrix.one_mul]; rfl)) le_rfl P l h
  exact ⟨φ', l', by rwa [identity_map_ofReal, Matrix.mul_one] at this⟩
end
variable (h3 : 3 < p) (G : hypothesis_structure_nonzero_weights e e.v.σ τ')
include G
theorem tau_comp_eq_comp : τ'.comp e.ι = e.ι.comp e.sigma_on_W := RingHom.ext fun _ => Subtype.ext ((G.co _).trans (e.hK.1 _).symm)
theorem map_sigma_lift (embed_to_r_vector : power_series_ring_properties) (K : hensel_lift_structure p e.H e.μ ⊤) (T : structure_equiv_lift u τ' ι) {r : PerfectoidData e.toLoc} {P : triplet_structure e} {h F f k} (m : is_admissible_triple_idempotent_eigenvalue_bounds 𝒞 P.y y' u e.v.σ)
    (bound_upper_root_height_bounds_3 : P.a ∈ unit_approximation_set D p 3) (t : rep_compatible_with_ring_map a r P h F f k) : ∃ Q : triplet_structure e, Q.a = u * P.a ∧ compatible_data e.v.σ P Q ∧ rep_compatible_with_ring_map b r Q (h.map e.σ)
      (F.map (MvPowerSeries.map e.sigma_on_W)) (((MvPowerSeries.map e.sigma_on_W).comp f).comp ι.toRingHom) (k.map (MvPowerSeries.map e.sigma_on_W)) := by
  obtain ⟨⟨φ₀, l₀, t⟩, E, o, q⟩ := t
  obtain ⟨E', o', c, map_ofReal_formula, z, one_le_I_one, one_le_two_pow_nat⟩ := T.on _ _ _ _ _ o m congruent_mod_N_refl
  obtain ⟨metric_det_is_unit, w, m, l⟩ := m
  have z := embed_to_r_vector p 1 _ _ hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1.1 r.nat_poly_bound_growth_bound_predicates.1.2.1
  refine ⟨⟨y', u * P.a, _⟩, rfl, ⟨c, _, _, _, relation_forward_direction (h := e.C (h * (k.map constantCoeff).map e.W.subtype)) map_ofReal_formula
    (by rw [← q]; exact eq_refl_idempotent_eigenvalue_bounds) bound_upper_root_height_bounds_3 one_le_I_one, relation_forward_direction map_ofReal_formula eq_refl_idempotent_eigenvalue_bounds (modular_set_mul_closed metric_det_is_unit bound_upper_root_height_bounds_3) one_le_two_pow_nat, fun f => G.co _,
    y', w, u, _, m, l, eq_refl_idempotent_eigenvalue_bounds⟩, T.height_bind_le K z.2.2.1 (z.2.1 _ r.nat_poly_bound_growth_bound_predicates.1) ⟨φ₀, l₀, extended_condition_map_ring_hom t _ (cons_bit embed_to_r_vector hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1)⟩, E', ?_, ?_⟩
  · rwa [← RingHom.comp_assoc _ e.ι, tau_comp_eq_comp G] at o'
  · rw [C_map_sigma_commute, Matrix.map_mul]; rfl
include h3
theorem exists_equiv (c : M.Coprime p) {a : refined_local_solution_data e.w 𝒞 e.s (3 * M)} (admissible_from_relation : a ∈ e.𝒜 _) (m : is_admissible_triple_idempotent_eigenvalue_bounds 𝒞 y y' u e.v.σ) :
    ∃ (b : refined_local_solution_data e.w 𝒞 e.s (3 * M)) (ι : b.R ≃+* a.R), structure_equiv_lift u τ' ι := by
  obtain ⟨-, w, h, l⟩ := id m
  obtain ⟨b, graded_alg_hom_iterated, ι, ⟨c₀, map_ofReal_formula, j, s, s'⟩, t⟩ := e.full_system_cond.conjugation_by_automorphism_trivial_weight _ τ' _ _ _ w (.inl sigma_is_unit) G.co h a admissible_from_relation
  have c' := (abs_le_one_cases h3).mul_left c
  have m' : 0 < 3 * M := Nat.pos_of_ne_zero fun z => (hasDerivAt_product_scaled (p := p)).ne_one (by simpa [z] using c')
  refine ⟨b, ι, ⟨admissible_from_relation, graded_alg_hom_iterated⟩, ⟨_, _, m⟩, fun i => ⟨(congrArg ι (s.1 i).1).symm.trans (s'.1 i).1,
    fun c => (congrArg ι ((s.1 i).2 c)).symm.trans ((s'.1 i).2 c)⟩, e.full_system_cond.iso _ a admissible_from_relation b graded_alg_hom_iterated c₀ map_ofReal_formula ι j s s', ?_⟩
  rintro x z E z' v o ⟨-, w', h', l'⟩ q
  obtain ⟨E', o'⟩ := t x z E z' w' o h' (eqv_implies_congruent_mod m' c' (relation_M_transitive (l' _ m' c') (relation_M_transitive q (relation_M_symmetric (l _ m' c')))))
  have one_le_I_one := composition_map_relation_preservation h3 (Dvd.intro M rfl) s'.2 o
  have one_le_two_pow_nat := composition_map_relation_preservation h3 (Dvd.intro M rfl) s.2 o'
  rw [Units.val_one, identity_map_ofReal, identity_map_ofReal, Matrix.one_mul] at one_le_I_one one_le_two_pow_nat
  exact ⟨E', o', c₀, map_ofReal_formula, _, one_le_I_one, one_le_two_pow_nat⟩
variable (fn : homomorphism_compatibility) (mk_indexed_function : ring_homomorphism_properties) (c : M.Coprime p) {a a' b b' : refined_local_solution_data e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : structure_equiv_lift u τ' ι) (T' : structure_equiv_lift u' τ' ι') (h_m_prime_bound : κ ∈ unit_approximation_set D p 3)
include fn mk_indexed_function
theorem transfer_p_adic_approximation_main (o : weight_lattice_closure e N α y) (m : is_admissible_triple_idempotent_eigenvalue_bounds 𝒞 y z v e.v.σ) (m' : is_admissible_triple_idempotent_eigenvalue_bounds 𝒞 (transpose_2 α y) z' v' e.v.σ) (q : semiconj_map p β * v = v' * semiconj_map p α) :
    weight_lattice_closure e N β z := by
  obtain ⟨d, β₀, h_div_exists, θ, h, c, k, k', rfl, t, h_theta_prop, s, s', q'⟩ := o
  obtain ⟨w, complement_wrt_subalgebra_sup⟩ := (e.M_of.fix _ (.inl sigma_is_unit)).2
  obtain ⟨W, mul_W_is_zero, l⟩ := G.preserves_mem _ _ _ complement_wrt_subalgebra_sup
  have mem_sup_iff_sub_mul : is_admissible_triple_idempotent_eigenvalue_bounds 𝒞 D.y₀ D.y₀ W e.v.σ := ⟨mul_W_is_zero, w, complement_wrt_subalgebra_sup, l⟩
  have f := (cauchy_seq_rat_is_int t).mul ((cauchy_seq_rat_is_int e.M_of.opaque_composition_claim).pow N)
  rw [← hom_composition_action, q', hom_composition_action, fixed_point_eigenvalue_one e.tower_one_lower_bound.1.2.2 f.2.2] at m'
  obtain ⟨β₁, k₁, rfl, q₁⟩ := admissible_beta_existence h3 fn k mem_sup_iff_sub_mul m
  obtain ⟨β₁', k₁', -, q₁'⟩ := admissible_beta_existence h3 fn k' mem_sup_iff_sub_mul m'
  refine ⟨d, β₁, β₁', θ, h, c, k₁, k₁', rfl, t, h_theta_prop, s, s', embedding_rat_injective (cancel_mul_left h3 mul_W_is_zero.1 ?_)⟩
  rw [map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2 β₁', mul_assoc, mul_assoc, q₁, ← scalar_theta_commutation h3 mk_indexed_function e.tolocal_data_structure_weight_decomposition_proximity mem_sup_iff_sub_mul f, ← mul_assoc, ← mul_assoc, q, q₁', mul_assoc, mul_assoc,
    ← map_preserves_multiplication_p_adic_valuation_galois_2, ← map_preserves_multiplication_p_adic_valuation_galois_2, q']
include c T T' h_m_prime_bound
theorem transform_existence {ξ index_map_2 Γ} (o : weight_lattice_closure e N α y) (t : principal_element_conditions e N a a' κ α y ξ index_map_2 Γ) : ∃ β z, weight_lattice_closure e N β z ∧
    principal_element_conditions e N b b' (u' * κ * u⁻¹) β z ((τ'.comp ξ).comp ι.toRingHom) ((τ'.comp index_map_2).comp ι'.toRingHom) (Γ.map τ') := by
  obtain ⟨k, g, E, E', s, s', q⟩ := t
  obtain ⟨_, _, m₀⟩ := T.u0
  obtain ⟨_, _, m₀'⟩ := T'.u0
  have m0 : 0 < M := Nat.pos_of_ne_zero fun z => (hasDerivAt_product_scaled (p := p)).ne_one (by simpa [z] using c)
  obtain ⟨z, v, m, g1⟩ := G.linear_combination_of_evaluations h3 m0 c m₀ (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from s))
  obtain ⟨z', v', m', g2⟩ := G.linear_combination_of_evaluations h3 m0 c m₀' (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from s'))
  obtain ⟨β, bilinear_subadditivity, rfl, w⟩ := admissible_beta_existence h3 fn k m m'
  obtain ⟨E₁, one_le_I_one, c₁, map_ofReal_formula, ζ, r1, r2⟩ := T.on _ _ _ _ _ s m g1
  obtain ⟨E₂, one_le_two_pow_nat, c₂, mc', ζ', minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := T'.on _ _ _ _ _ s' m' g2
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (hasDerivAt_product_scaled (p := p)).ne_zero)
  refine ⟨β, z, transfer_p_adic_approximation_main h3 G fn mk_indexed_function o m m' w, bilinear_subadditivity, ?_, E₁, E₂, one_le_I_one, one_le_two_pow_nat, ?_⟩
  · have i := integral_iff_unit_everywhere.1 m.1.2.2
    have := rel_mul_right (integral_iff_unit_everywhere.1 m₀.1.2.2) (rel_mul_left i (relation_M_symmetric g1))
    rw [mul_assoc, right_inverse_in_units_set h3 m₀.1.1, left_inverse_in_units_set h3 m.1.1, mul_one, one_mul] at this
    rw [← mul_one (semiconj_map p β), ← right_inverse_in_units_set h3 m.1.1, ← mul_assoc, w]
    exact relation_M_transitive (rel_mul_right i (relation_M_transitive (rel_mul_left (fun _ => modular_set_implies_condition m'.1) g) (rel_mul_right (fun _ => modular_set_implies_condition h_m_prime_bound) g2)))
      (rel_mul_left (fun _ => modular_set_implies_condition (modular_set_mul_closed m₀'.1 h_m_prime_bound)) this)
  rw [G.sg c₁ map_ofReal_formula c₂ mc' _ α β ζ ζ' y z v v' E E' E₁ E₂ (((p : ℂ) ^ (2 * N))⁻¹ • Γ.map e.w.V.subtype) k r1 minimum_exponential_sum_implies_zero_derivative m m' w r2 fin24_to_fin4_integer_table
    (by rw [Matrix.smul_mul, ← q, inv_smul_smul₀ n0]), ← Matrix.smul_mul]
  refine congrArg (· * E₁) (Matrix.ext fun i j => ?_)
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, map_natCast, mul_inv_cancel_left₀ n0]
  exact (G.co _).symm
theorem transport_relation_under_ring_hom (bij : Function.Bijective e.sigma_on_W) {j : e.W →+* A} {s : A →+* A} (q : s.comp j = j.comp e.sigma_on_W) {x x' Γ}
    (h : pairing_with_nu_definition e N a a' κ j x x' Γ) :
    pairing_with_nu_definition e N b b' (u' * κ * u⁻¹) j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) := fun i f hf => by
  have z : e.sigma_on_W.comp (RingEquiv.ofBijective _ bij).symm.toRingHom = .id _ :=
    RingHom.ext (RingEquiv.ofBijective _ bij).apply_symm_apply
  generalize (RingEquiv.ofBijective _ bij).symm.toRingHom = σ at z
  rw [← val_comp_sigma_eq (σ := σ) (by rw [q, RingHom.comp_assoc, z]; rfl), ← map_natCast s, ← map_pow]
  refine map_dvd s (h i _ fun α y ξ index_map_2 Γ' o t => ?_)
  obtain ⟨β, y', o', t'⟩ := transform_existence h3 G fn mk_indexed_function c T T' h_m_prime_bound o t
  obtain ⟨w, d⟩ := hf _ _ _ _ _ o' t'
  rw [← val_comp_sigma_eq (σ := σ) (by rw [tau_comp_eq_comp G, RingHom.comp_assoc, z]; rfl)] at d
  refine ⟨⟨e.v.σ.symm w, (e.valuation_power_set_bound _).2 (by rw [← G.nu, RingEquiv.apply_symm_apply]; exact (e.valuation_power_set_bound _).1 w.2)⟩,
    Subtype.ext (e.v.σ.injective ?_)⟩
  rw [← G.co, d]
  simp
omit h3 G fn mk_indexed_function c T T' h_m_prime_bound
theorem opaque_combinatorial_conclusion (fn : homomorphism_compatibility) (mk_indexed_function : ring_homomorphism_properties) (leaf_2 : loc_global_hypotheses) (embed_to_r_vector : power_series_ring_properties) (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (grp : ring_structure_axiom) (property_one_from_group_and_function : equivariant_polynomial_functor_property) :
    equivariant_lift_property := fun D 𝒞 g ite_choice => by
  obtain ⟨c1, -, K⟩ := modulus_exponent_shifted.main_structure_holds ty nat gl_int_to_matrix_R _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g ite_choice
  obtain ⟨abs_le_one_cases, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D 𝒞 g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩, ⟨k', pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩, st⟩ countable_polynomial box_theta_transform => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace property_one_from_group_and_function := fun P => (property_one_from_group_and_function p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ hasDerivAt_product_scaled (by omega) (modulus_exponent_shifted.power_bounds e.toapprox_condition_A)
  have h3 := K.hp.2
  simp only [pow_one] at property_one_from_group_and_function
  obtain ⟨τ', G⟩ := (sigma_iterate_existence h3 fn grp).1
  have bij := (leaf_2.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, map_sigma_preserved_p_adic_approximation_main_3 embed_to_r_vector bij 𝔞.ok⟩, rfl, rfl, ⟨_, G_set_map_sigma_closed (.inr rfl) matrix_right_inverse, quotient_ker_map_first matrix_left_inverse e.σ.toRingHom,
    ?_⟩, ⟨_, G_set_map_sigma_closed (.inr rfl) pair_four_eq_neg_2, quotient_ker_map_first K_difference_in_span e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (property_one_from_group_and_function P P' countable_polynomial).2.2.2.2 _ _ unit_shift_lemma
    rwa [Matrix.map_mul] at this
  · have := (property_one_from_group_and_function Q Q' box_theta_transform).2.2.2.2 _ _ bounded_isotropic_set_cardinality
    rwa [Matrix.map_mul, map_sigma_commute] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, admissible_from_relation, ma', bound_upper_root_height_bounds_3, h_frame_k_eq, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o.1))
  obtain ⟨b, ι, T⟩ := exists_equiv h3 G (c.pow_left 2) admissible_from_relation m
  obtain ⟨b', ι', T'⟩ := exists_equiv h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, delta_x_expansion_sum, t1⟩ := map_sigma_lift G embed_to_r_vector K T m bound_upper_root_height_bounds_3 t
  obtain ⟨Q₂, a2, delta_eq_difference, t2⟩ := map_sigma_lift G embed_to_r_vector K T' m' h_frame_k_eq t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := cons_bit embed_to_r_vector hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1
  rw [map_sigma_commute, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds _ (iterate_ring_hom_compatibility q N)] at t2
  have ψ' := transport_relation_under_ring_hom h3 G fn mk_indexed_function (c.pow_left 2) T T' (modular_set_mul_closed h_frame_k_eq (inverse_in_level_set h3 bound_upper_root_height_bounds_3)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.transfer_relation_c K r.local_ring_lift_condition.1 fun φ => ideal_relation_map s (ty φ) (ideal_pp_map s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, factorial_power_bound_inductive_growth_and_conjugacy_bounds _ s1, Matrix.map_mul (f := MvPowerSeries.map e.sigma_on_W), Matrix.map_mul (f := MvPowerSeries.map e.sigma_on_W),
    inv_map_ring_hom (bounded_det_F z), matrix_construction_map_ring_hom q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((property_one_from_group_and_function P P' countable_polynomial).1 _ _ delta_x_expansion_sum).1 e1, ((property_one_from_group_and_function Q Q' box_theta_transform).1 _ _ delta_eq_difference).1 e2, T.m.2, T'.m.2, a1 ▸ modular_set_mul_closed m.1 bound_upper_root_height_bounds_3,
    a2 ▸ modular_set_mul_closed m'.1 h_frame_k_eq, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
