import Proofs.dual_basis_integral_ext

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_integral_extension
open Matrix NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism Box_g6_eval
open Subring (inclusion)

theorem compose_single {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : f = g) (a : A) : f a = g a := RingHom.congr_fun h a
theorem finite_transversal (diophantine_approximation_property_holds_integral_extension_automorphism : diophantine_approximation_property_integral_extension_automorphism) {D : data_bundle_almost_complex_lattice_automorphic} {d L : ℕ} (𝓗 : Set (sq_matrix D.n ℚ)) (h : ∀ α ∈ 𝓗, multiplier_structure D D d α) (l : chain_threshold_structure L) : ∃ (I : Type) (_ : Finite I)
    (α : I → sq_matrix D.n ℚ), (∀ i, α i ∈ 𝓗) ∧ ∀ β ∈ 𝓗, ∃ i, ∃ γ ∈ D.tag_of L, β = map_int_to_rat γ.1 * α i := by
  obtain ⟨𝒮, k⟩ := (diophantine_approximation_property_holds_integral_extension_automorphism D).2.2.1 d L l
  choose α a γ b c using fun i : {β : 𝒮 // ∃ α ∈ 𝓗, ∃ γ ∈ D.tag_of L, α = map_int_to_rat γ.1 * β} => i.2
  refine ⟨_, inferInstance, α, a, fun β m => ?_⟩
  obtain ⟨β₀, u, g, w, e⟩ := k β (h β m)
  exact ⟨⟨⟨β₀, u⟩, β, m, g, w, e⟩, _, mul_mem w (inv_mem (b _)), by rw [c, ← mul_assoc, ← character_mul_homomorphism, inv_mul_cancel_right]; exact e⟩
theorem factorization_exponent_stability_result {n : ℕ} (h : n ≠ 0) (V : ValuationSubring ℂ) : ∃ (ζ : V) (ω : algebraic_closure_Q_in_C), IsPrimitiveRoot ζ n ∧ ω.1 = ζ :=
  have k := Complex.isPrimitiveRoot_exp n h
  have i := k.isIntegral h.bot_lt
  ⟨⟨_, cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent (R := ℤ) i V fun n => by simp⟩, ⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩,
    .of_map_of_injective (f := V.subtype) k Subtype.val_injective, rfl⟩
theorem congruence_group_action_mul {p L : ℕ} [Fact p.Prime] {v : transcendental_witness p} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {a : refined_local_solution_data v C s L} {γ x y E} (g : γ ∈ D.tag_of L)
    (h : a.is_pull_family x (multiplicative_action_instance γ y) E) : a.is_pull_family x y (E * le_pow_base_bound (map_int_to_rat γ.1)) :=
  ((a.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, by rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one], by
    rw [← eq_int_cast_map, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, ← character_mul_homomorphism, mul_inv_cancel, Units.val_one, norm_one_integral_extension_automorphism, one_integral_extension_automorphism, Matrix.mul_one]⟩
section
variable {N m : ℕ} {a b c d : sq_matrix N ℂ} {r : ℂ} {E E' : Matrix (Fin N) (Fin m) ℂ} {q : sq_matrix m ℂ}
theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds (h : r • (a * b) = c * d) (t : E' * q = b * E) : r • (a * E' * q) = c * (d * E) := by
  rw [Matrix.mul_assoc, t, ← Matrix.mul_assoc, ← Matrix.smul_mul, h, Matrix.mul_assoc]
theorem lift_factorization_existence (h : E.rank = N) (t : a * E = b * E) : a = b := by
  obtain ⟨X, h⟩ := mat_inv_preserves_representation h
  rw [← mul_one a, ← h, ← Matrix.mul_assoc, t, Matrix.mul_assoc, h, mul_one]
end

theorem main_result_final (pushout_derivation_lifting : pushout_and_derivation_lifting) (shift_deriv : ring_homomorphism_transfer) (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (exists_compl_x : p_adic_completion_uniqueness) (diophantine_approximation_property_holds_integral_extension_automorphism : diophantine_approximation_property_integral_extension_automorphism) (co_exp_ad_eq_xi : period_axiom) (pt : embedding_existence_property) (reg : ring_closure_property) (commute_conjugate_swap : galois_action_on_lattices) (valuation_nonvanishing_property_from_lifting : valuation_nonvanishing_property)
    (sat : localization_property) : functor_preserves_tg := fun D C s K W _ H N A p _ v P _ _ M _ a ⟨R, _, δ, ι, h⟩ a' ⟨R', _, δ', ι', h'⟩ e o α₀ => by
  obtain ⟨I, _, α, hα, rep⟩ := finite_transversal diophantine_approximation_property_holds_integral_extension_automorphism (local_data_structure_local_embedding_approximation_2 v D (3 * M) e o α₀) (fun _ m => m.1) δ.left_right_mul.cocycle_ray_open.1
  obtain ⟨_, _, un, q, int_to_rat_coe, sum_of_coefficients⟩ := p_adic_lift_bound A P exists_compl_x sat h
  obtain ⟨_, _, -, q', h_computable, pn'⟩ := p_adic_lift_bound A P exists_compl_x sat h'
  have cn := Nat.Coprime.mul_left int_to_rat_coe h_computable
  have n0 : q * q' ≠ 0 := fun z => P.pr.1.ne_one (by simpa [z] using cn)
  have p0 : ∀ (F : Type) [Field F] [CharZero F], IsUnit (p : F) := fun F _ _ => .mk0 _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)
  obtain ⟨ζ, ω, tensor_decomp_wit, hω⟩ := factorization_exponent_stability_result n0 v.V
  have one_le_I_one : ω ^ (q * q') = 1 := Subtype.ext ((congrArg (· ^ _) hω).trans (congrArg Subtype.val tensor_decomp_wit.pow_eq_one))
  obtain ⟨C_times_plus_T_pow, hd, hW⟩ := dvd_map A shift_deriv etale_eval2_hom_property δ.left_right_mul.etale_and_subring
  obtain ⟨inner_prod_shift, hd', -⟩ := dvd_map A shift_deriv etale_eval2_hom_property δ'.left_right_mul.etale_and_subring
  obtain ⟨B₀, _, pr, μ, μ', ρ, c, c', w, d₀, z, combined_gauge_map⟩ := fin2_to_int_embedding A (fun i => (hα i).1) δ.left_right_mul.le δ'.left_right_mul.le (fun l a => hW l a ▸ (C_times_plus_T_pow l a).2) hd' n0 one_le_I_one
  have monomial_to_poly := z.eta_properties A δ.left_right_mul.le δ'.left_right_mul.le fun i => (hα i).1
  have op := fun i => z.graph_is_open A i δ.left_right_mul.le δ'.left_right_mul.le reg combined_gauge_map (hα i).1 δ.left_right_mul.cocycle_ray_open δ'.left_right_mul.cocycle_ray_open
  have w_of_EE_identity : w ^ (q * q') = 1 := sub_eq_zero.1 (z.inj _ fun i => by rw [map_sub, map_pow, z.complement_wrt_subalgebra_sup, ← map_pow, one_le_I_one, map_one, map_one, sub_self])
  have downward_map : ∀ l k, d₀ l (w ^ k) = 0 := fun l k => by
    rw [Derivation.leibniz_pow, z.inj (d₀ l w) fun i => (z.product_height i l w).trans (derivation_of_root_of_unity_is_zero _ n0 (by rw [← map_pow, w_of_EE_identity, map_one])), smul_zero, smul_zero]
  obtain ⟨Q, _, η, β, η', e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication, matrix_of_pair_index, dq⟩ := triple_pushout_existence pushout_derivation_lifting (ι.comp δ.lam) μ (ι'.comp δ'.lam) μ' (fun o : saturation_set a (q * q') ζ => o.1.1)
    (fun o => w ^ o.1.2) (fun o : saturation_set a' (q * q') ζ => o.1.1) fun o => w ^ o.1.2
  have u : IsUnit (p : Q) := map_natCast (β.comp ρ) p ▸ (p0 ℚ).map (β.comp ρ)
  have l1 : ∀ b, β (μ b) ∈ p_saturation p (η.range ⊔ η'.range) := fun b => subring_le_p_saturation (le_sup_left (a := η.range) ⟨_, compose_single e1 b⟩)
  have choice_q_H_pi_bound : ∀ b, β (μ' b) ∈ p_saturation p (η.range ⊔ η'.range) := fun b => subring_le_p_saturation (le_sup_right (a := η.range) ⟨_, compose_single e2 b⟩)
  have m_divisible_by_three : ∀ b, β (ρ b) ∈ p_saturation p (η.range ⊔ η'.range) := fun r => by
    obtain ⟨k, n, t, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.den_nz p P.pr.1.ne_one
    obtain ⟨t, g⟩ := (unit_from_congruence_mod_p h.cp.2.1 (mt Int.natCast_dvd_natCast.1 t) (b := n) (by simp)).exists_right_inv
    have x := congrArg (β.comp ρ) r.mul_den_eq_num
    have g := congrArg η g
    simp only [e, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, map_intCast, map_one, RingHom.comp_apply] at x g
    exact ⟨k, le_sup_left (a := η.range) ⟨r.num * t, by rw [map_mul, map_intCast]; linear_combination p ^ k * β (ρ r) * g - η t * x⟩⟩
  have it : ∀ b, IsIntegral (p_saturation p (η.range ⊔ η'.range)) (β b) := fun b => (is_integral_of_is_integral_projections z.inj (P := (p_saturation p (η.range ⊔ η'.range)).comap β) fun i =>
    integral_closure_monotone_valuation_subring_equivalence (S' := .map (pr i) _) (sup_le (sup_le (b := W.pS _ _) (fun a m => subset_integral_closure ⟨_, l1 ⟨a, m⟩, compose_single (z.m i) _⟩) fun _ ⟨a, m, e⟩ =>
      subset_integral_closure ⟨_, choice_q_H_pi_bound ⟨a, m⟩, (compose_single (z.m' i) _).trans e⟩) (adjoin_top_le_of_rationals_in fun r => ⟨_, m_divisible_by_three r, eq_ratCast ((pr i).comp ρ) r⟩))
      ((op i).1 ⟨b, rfl⟩)).map_of_comp_eq ((β.comp (Subring.subtype _)).codRestrict _ fun a => a.2) β rfl
  obtain ⟨B, j, j', rfl, rfl, fin, h_spec_map_eq_2, all, d_a_param⟩ := order u η η' (fun o : Option (_ × _) => β (o.elim c' fun x => c x.1 x.2)) (β w)
    (fun _ => it _) (IsIntegral.of_pow n0.bot_lt (by rw [← map_pow, w_of_EE_identity, map_one]; exact isIntegral_one)) fun T l g t b =>
      (bounded_height_and_index_main_implication.ge.trans (sup_le (sup_le ((le_sup_left.trans subring_le_p_saturation).trans l) fun _ ⟨b, e⟩ => e ▸ combined_gauge_map (T.comap β) (fun a => l (l1 a))
        (fun a => l (choice_q_H_pi_bound a)) (fun a => l (m_divisible_by_three a)) (fun a b => g (some (a, b))) (g none) t b) ((le_sup_right.trans subring_le_p_saturation).trans l))) trivial
  clear l1 choice_q_H_pi_bound m_divisible_by_three it bounded_height_and_index_main_implication
  have f1 : β.comp (μ.comp (inclusion δ.left_right_mul.le)) = (B.subtype.comp j).comp (ι.comp δ.φ) := congrArg (·.comp (inclusion δ.left_right_mul.le)) e1.symm
  have f2 : β.comp (μ'.comp (inclusion δ'.left_right_mul.le)) = (B.subtype.comp j').comp (ι'.comp δ'.φ) := congrArg (·.comp (inclusion δ'.left_right_mul.le)) e2.symm
  have gi := (solution_map_along_ring_hom (solution_map_along_ring_hom δ.iso ι) (B.subtype.comp j)).1
  obtain ⟨fl, li, amf_construction⟩ := evaluation_subspace.P.transfer_property_intertwiner_conjugation s _ _ _ Q _ _ _ _ d₀ c β _ _ (transfer_residue_etale_existence (A.etale_and_subring _).2.2.1 (β.comp (μ.comp (inclusion δ.left_right_mul.le)))) monomial_to_poly (f1 ▸ gi)
    (f2 ▸ (solution_map_along_ring_hom (solution_map_along_ring_hom δ'.iso ι') (B.subtype.comp j')).1)
  rw [f1, f2] at amf_construction
  obtain ⟨k, inverse_jacobian_column, e_map_i_idempotent⟩ : ∃ (k : ℕ) (inverse_jacobian_column : sq_matrix s.N B), inverse_jacobian_column.map B.subtype = ((p ^ k : ℕ) : Q) • ((δ'.g.map ι').map (B.subtype.comp j') * c.map β *
      ((δ.g.map ι).map (B.subtype.comp j))⁻¹) := by
    generalize (_ : sq_matrix s.N Q) * (_ : sq_matrix s.N Q) = g
    obtain ⟨k, t⟩ := equiv_extension_preserves_injectivity fun x : _ × _ => all (g x.1 x.2)
    exact ⟨k, of fun a b => ⟨_, t (a, b)⟩, Matrix.ext fun a b => congrArg (· * g a b) (Nat.cast_pow p k).symm⟩
  have cm : ∀ x : Q →+* ℂ, (p : ℂ) ^ k • (δ'.g.map ((x.comp (B.subtype.comp j')).comp ι') * c.map (x.comp β)) =
      inverse_jacobian_column.map (x.comp B.subtype) * δ.g.map ((x.comp (B.subtype.comp j)).comp ι) := fun x => by
    have := congrArg (fun g => (g * (δ.g.map ι).map (B.subtype.comp j)).map x) e_map_i_idempotent
    simp only [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 gi.1)] at this
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, map_natCast, Nat.cast_pow] at this
    exact this.symm
  have comp_range_restrict_eq : ∀ {F : Type} [Field F] {i} {ε : (pr i).range →+* F} {x : Q →+* F}, ε.comp (pr i).rangeRestrict = x.comp β →
      ∀ (b : (pr i).range) m, ε b = x (j (ι (δ.φ ⟨b.1, m⟩))) := fun t b m => (congrArg _ (Subtype.ext (compose_single (z.m _) ⟨b.1, δ.left_right_mul.le m⟩).symm)).trans
    ((compose_single t _).trans (congrArg _ (compose_single f1 ⟨b.1, m⟩)))
  have al : ∀ b, (b ∈ Set.range (j' ∘ a'.t) ∨ ∃ r r', b = inverse_jacobian_column r r') → ∀ (F : Type) [Field F] [CharZero F] (x : B →+* F),
      IsAlgebraic (x.comp j).range (x b) := fun b m F _ _ x => by
    obtain ⟨y, rfl⟩ := extend_ring_hom_from_p_saturation u all x (p0 F)
    let y' := (algebraMap F (AlgebraicClosure F)).comp y
    let T := is_algebraic_evaluation_algebra_structure ((y.comp B.subtype).comp j).range (AlgebraicClosure F)
    have m1 : ∀ r, y' (j r) ∈ T := fun r => (isAlgebraic_algebraMap (A := F) (((y.comp B.subtype).comp j).rangeRestrict r)).algebraMap
    obtain ⟨i, ε, t⟩ := bounded_factorial_instance z.inj (y'.comp β)
    have double_poly_map : ∀ b, y' (β b) ∈ T := fun b => (congrArg (· ∈ T) (compose_single t b)).mp (integral_element_in_subfield (op i).2 (z.sub_2 i).2.2
      (fun l => (z.sub_2 i).1 (δ.left_right_mul.le (A.f_in_S_j l))) ε T (fun _ => integral_element_in_algebraic_subfield) (fun l => (congrArg (· ∈ T) (comp_range_restrict_eq t ⟨_, _⟩ (A.f_in_S_j l))).mpr (m1 _)) _)
    have ad_J_is_idempotent_cubed : ∀ r, y' (j' (ι' r)) ∈ T := fun r => integral_element_in_algebraic_subfield (integral_over_subfield pushout_derivation_lifting δ'.to_onnf_abbrev.1 ((y'.comp (B.subtype.comp j')).comp ι') T
      (fun l => (congrArg (y' · ∈ T) (compose_single f2 _)).mp (double_poly_map _)) r)
    refine (isAlgebraic_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).1 (show y' b ∈ T from ?_)
    obtain ⟨l, rfl⟩ | ⟨r, r', rfl⟩ := m
    · exact (congrArg (fun r => y' (j' r) ∈ T) (h'.t l).1).mpr (ad_J_is_idempotent_cubed _)
    rw [← unit_map_inv_eq_inv_map_derivation_integral_extension (solution_map_along_ring_hom δ.iso ι).1.1] at e_map_i_idempotent
    refine (congrArg (y' · ∈ T) (congrFun₂ e_map_i_idempotent r r')).mpr (mul_mem (natCast_mem (T.toSubring.comap y') _)
      (matrix_mul_entries_in_subring_derivation_integral_extension (matrix_mul_entries_in_subring_derivation_integral_extension ?_ ?_) ?_ r r'))
    exacts [fun _ _ => ad_J_is_idempotent_cubed _, fun _ _ => double_poly_map _, fun _ _ => m1 _]
  refine ⟨B, _, j, j', ⟨_, h_spec_map_eq_2⟩, ζ, k, inverse_jacobian_column, ⟨fin, _, cn, Subtype.ext ((map_pow β _ _).symm.trans (w_of_EE_identity ▸ map_one β)), tensor_decomp_wit.pow_eq_one⟩,
    fun x x' Γ => ⟨?_, ?_⟩, Nat.cast_pow (α := B) p k ▸ (scalar_map_transfer_property e_map_i_idempotent).1 fl li, fun i => ?_, fun b m => ⟨insert_root j b (al b m), al b m⟩,
    fun i₀ f co F _ _ O x mem_valuation_subring => ?_⟩
  · rintro ⟨x, scaled_card_term, rfl, rfl, rfl⟩
    obtain ⟨y, hy⟩ := extend_ring_hom_from_p_saturation u all (orbit_embedding v x) (p0 ℂ)
    obtain ⟨i, ε, t⟩ := bounded_factorial_instance z.inj (y.comp β)
    have t1 : (y.comp β).comp μ = (orbit_embedding v ((x.comp j).comp ι)).comp δ.lam :=
      (congrArg y.comp e1.symm).trans (congrArg (RingHom.comp · (j.comp (ι.comp δ.lam))) hy)
    have t2 : (y.comp β).comp μ' = (orbit_embedding v ((x.comp j').comp ι')).comp δ'.lam :=
      (congrArg y.comp e2.symm).trans (congrArg (RingHom.comp · (j'.comp (ι'.comp δ'.lam))) hy)
    have r : ∀ (b : B) k, b.1 = β (w ^ k) → x b = ζ ^ k := fun b k t => by
      rw [← scaled_card_term, ← map_pow]; exact congrArg x (Subtype.ext (t.trans (map_pow β w k)))
    obtain ⟨γ, m, y', g, g', t⟩ := z.conjugate_sandwich_eq_id A P pt co_exp_ad_eq_xi commute_conjugate_swap δ.left_right_mul δ'.left_right_mul δ.distance_bound_for_approximants_probabilistic_independence_bounds (hα i) (op i).2 ε t
      (fun b c t => (compose_single t1 b).trans (sum_of_coefficients _ ζ n0 (dvd_mul_right _ _) tensor_decomp_wit (x.comp j) (fun o => r _ _ (g_inverse_lipschitz o)) b c t))
      fun b c t => (compose_single t2 b).trans (pn' _ ζ n0 (dvd_mul_left _ _) tensor_decomp_wit (x.comp j') (fun o => r _ _ (eventually_property_c_at_top o)) b c t)
    refine ⟨γ, m, y', _, _, (h.on _ _ _).2 ⟨(t1 ▸ g :), rfl⟩, (h'.on _ _ _).2 ⟨(t2 ▸ g' :), rfl⟩, ?_⟩
    have := factorial_power_bound_inductive_growth_and_conjugacy_bounds (cm y) t
    rwa [← RingHom.comp_assoc, ← RingHom.comp_assoc, hy] at this
  · rintro ⟨γ, m, y, E, E', b, b', t⟩
    obtain ⟨i, γ, g, rfl⟩ := rep γ m
    rw [hom_composition_action, hom_group_action_equiv] at b'
    obtain ⟨g, e'⟩ := (h'.on _ _ _).1 (congruence_group_action_mul g b')
    obtain ⟨x₀, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := z.ev A i δ.left_right_mul.le δ'.left_right_mul.le combined_gauge_map (hα i).1 ((h.on _ _ _).1 b).1 g
    have r : ∀ k, (ζ ^ k).1 = x₀ (w ^ k) := fun k => by rw [map_pow, card_le_two_pow_T, hω]; rfl
    obtain ⟨y₁, c1, rfl, c2⟩ := matrix_of_pair_index (orbit_embedding v x) x₀ (orbit_embedding v x') bound_iterated k_leq_R_bound (fun τ => (congrArg _ (τ.2.2 x _ _ b)).trans (r _))
      fun τ => (congrArg _ (τ.2.2 x' _ _ b')).trans (r _)
    refine ⟨(y₁.comp B.subtype).codRestrict v.V fun r => cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent (pade_approximation_main.general_block_matrix.cauchy_seq_rat_is_int fin (y₁.comp B.subtype) v.V.toSubring
      (fun _ m => (sup_le (fun _ ⟨r, e⟩ => e ▸ (congrArg (· ∈ v.V) (compose_single c1 r)).mpr (x r).2) fun _ ⟨r, e⟩ => e ▸
        (congrArg (· ∈ v.V) (compose_single c2 r)).mpr (x' r).2 : j.range ⊔ j'.range ≤ v.V.toSubring.comap (y₁.comp B.subtype)) m) r) v.V fun r => r.2,
      Subtype.ext (card_le_two_pow_T.trans hω), RingHom.ext fun r => Subtype.ext (compose_single c1 r), RingHom.ext fun r => Subtype.ext (compose_single c2 r), ?_⟩
    have := factorial_power_bound_inductive_growth_and_conjugacy_bounds (cm y₁) block_matrix_assembly
    rw [c1, c2] at this
    rw [mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, e'] at t
    exact lift_factorization_existence (a.fr _ _ _ b).2.1.1 (t.symm.trans (this.trans (congrArg _ ((h.on _ _ _).1 b).2.symm)))
  · have h_delta_kronecker : ∀ b, d₀ i (μ (inclusion δ.left_right_mul.le ((W.P δ.j).t b))) = if i = b then 1 else 0 := fun b => ((monomial_to_poly.ext i).1 _).trans (by
      rw [((A.etale_and_subring _).2.1.dt i b).1]; split_ifs <;> simp)
    obtain ⟨d, d1, d2, d3⟩ := dq (a.d i) (d₀ i) (.mk' (fun f => ∑ l, β (d₀ i (μ' (inclusion δ'.left_right_mul.le ((W.P δ'.j).t l)))) * j' (a'.d l f))
      fun f g => by simp [mul_add, Finset.sum_add_distrib]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp; ring) (fun b => by
        rw [hd' _ μ' _ b, map_sum, AddMonoidHom.mk'_apply]
        exact Finset.sum_congr rfl fun l _ => (congrArg _ ((congrArg (fun r => (j' r).1) (hd'.eq (φ := ι'.comp δ'.lam)
          (fun b => (congrArg _ (h'.t b).1).symm.trans (a'.dt l b)) b)).trans (compose_single e2 _))).trans (map_mul β _ _).symm)
      (fun o => ⟨derivation_of_root_of_unity_is_zero _ n0 o.2.1, downward_map _ _⟩) (fun o => ⟨by simp [derivation_of_root_of_unity_is_zero _ n0 o.2.1], downward_map _ _⟩)
      fun b => ⟨C_times_plus_T_pow i b, hd.eq (φ := ι.comp δ.lam) (fun b => (congrArg _ (h.t b).1).symm.trans (a.dt i b)) b, hd.eq h_delta_kronecker b⟩
    replace d3 : ∀ f, d (j' f) = ∑ l, d (j' (a'.t l)) * j' (a'.d l f) := fun f => (d3 f).trans (by
      rw [AddMonoidHom.mk'_apply]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * _) ((d2 _).symm.trans (congrArg d ((compose_single f2 _).trans
        (congrArg (fun r => (j' r).1) (h'.t l).1.symm)))))
    obtain ⟨k₀, t⟩ := equiv_extension_preserves_injectivity fun l => all (d (j' (a'.t l)))
    obtain ⟨k₁, d', t⟩ := d_a_param d k₀ (fun r => d1 r ▸ mul_mem (pow_mem (natCast_mem _ p) _) (j _).2) fun r =>
      (congrArg (_ * · ∈ B) (d3 r)).mpr (by
        rw [Finset.mul_sum]; exact sum_mem fun l _ => mul_assoc (G := Q) _ _ _ ▸ mul_mem (t l) (j' _).2)
    have t' : ∀ f, (p : Q) ^ k₁ * d (j' f) = ∑ l, (d' (j' (a'.t l))).1 * j' (a'.d l f) := fun f => by
      simp only [d3 f, t, Finset.mul_sum, mul_assoc]
    refine ⟨k₁, d', fun f => Subtype.ext ((t _).trans (congrArg _ (d1 f))), fun f => Subtype.ext ((t _).trans ((t' f).trans (by
      simp [mul_comm]))), (scalar_map_transfer_property e_map_i_idempotent).2 d' (((p : Q) ^ k₁) • d) _ _ t ?_⟩
    convert amf_construction (((p : Q) ^ k₁) • d) _ _ (linear_combination_derivation_integral_extension (ι := Unit) (fun _ => (h.t i).2) (c := fun _ => (p : Q) ^ k₁) fun f =>
      (congrArg _ (d1 f)).trans (Fintype.sum_unique fun _ : Unit => _).symm) (linear_combination_derivation_integral_extension (fun l => (h'.t l).2) t') fun b => by
        simp [d2, h_delta_kronecker] using 4 <;> ext <;> simp
  obtain ⟨y, rfl⟩ := extend_ring_hom_from_p_saturation u all x (p0 F)
  obtain ⟨i, ε, t⟩ := bounded_factorial_instance z.inj (y.comp β)
  let G := fun l => (pr i).rangeRestrict (μ' (inclusion δ'.left_right_mul.le ⟨_, A.f_in_S_j l⟩))
  have hG : ∀ l, (G l).1 = (W.ζ (α i) (W.i δ'.j))⁻¹ * W.ζ (α i) l := fun l =>
    (compose_single (z.m' i) _).trans ((A.pi_of_f_equals_zeta_ratio (hα i).1 _ _).trans (div_eq_inv_mul _ _))
  have r : ∀ l, ε (G l) = y (j' (ι' (δ'.φ ⟨_, A.f_in_S_j l⟩))) := fun l => (compose_single t _).trans (congrArg y (compose_single f2 _))
  replace r : ∀ l, ε (G l) = (y.comp B.subtype) (j' (f l)) * ε (G i₀) := fun l => by
    rw [r, r, ← ((sat D C s K W _ H N A p v P _ _ δ' a' ι' h').2.2.1 (fun l => ⟨_, A.f_in_S_j l⟩) fun _ => rfl).2 i₀ f co l, map_mul]
    exact map_mul y _ _
  obtain ⟨T, hT, g⟩ := valuation_nonvanishing_property_from_lifting D C s K W _ H N A p v P δ.j _ _ _ G _ (hα i).1 (δ.left_right_mul.le.trans (z.sub_2 i).1) hG F O ε
    (fun b m => comp_range_restrict_eq t b m ▸ mem_valuation_subring _) (fun b b' m g => comp_range_restrict_eq t b (m ▸ A.kappa_in_S_j b') ▸ (O.valuation_eq_one_iff _).1
      ((un b' _ m g).map (((y.comp B.subtype).comp j).codRestrict O mem_valuation_subring))) ⟨W.i δ'.j, by
      rw [show G _ = 1 from Subtype.ext ((hG _).trans (inv_mul_cancel₀ (A.zeta_alpha_nonzero (hα i).1 (A.zeta_one_nonzero _)))), map_one]; exact one_ne_zero⟩
  refine ⟨T, hT, fun l m => ⟨left_ne_zero_of_mul (r l ▸ (g l m).1), fun l' => ?_⟩⟩
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul (r l ▸ (g l m).1)), ← r, ← r]
  exact (g l m).2 l'

end almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_integral_extension
