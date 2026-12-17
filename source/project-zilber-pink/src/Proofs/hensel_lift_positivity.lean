import Proofs.isometry_lattice_bounds
import Proofs.adjugate_intertwining
import Proofs.adic_fixed_point_matrix
import Proofs.lie_algebra_weight_support
import Proofs.equivariant_homomorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A hiding power_bounds
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {n p d : ℕ} {α : sq_matrix D.n ℚ}

theorem bounded_factorial_instance {A B : sq_matrix n ℚ} (h : ∀ a, B *ᵥ a = 0 → A *ᵥ a = 0) : ∃ X, A = X * B := by
  obtain ⟨s, hs⟩ := B.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective B.mulVecLin.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨A * LinearMap.toMatrix' g, mulVec_injective (funext fun v => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  refine h _ ?_
  rw [mulVec_sub, sub_eq_zero]
  exact ((congrArg (B *ᵥ ·) (LinearMap.congr_fun hg ⟨_, v, rfl⟩)).trans (congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, v, rfl⟩))).symm
theorem commute_adjoin_element {R : Type} [CommRing R] (φ : ℚ →+* R) {X θ : sq_matrix n ℚ} (h : θ ∈ Algebra.adjoin ℚ {X}) {M : sq_matrix n R}
    (c : Commute M (φ.mapMatrix X)) : Commute M (φ.mapMatrix θ) := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h ▸ c
  | algebraMap q => exact (show φ.mapMatrix (algebraMap ℚ (sq_matrix n ℚ) q) = scalar (Fin n) (φ q) from diagonal_map (map_zero φ)) ▸
      (scalar_commute _ (Commute.all _) M).symm
  | add _ _ _ _ a b => rw [map_add]; exact a.add_right b
  | mul _ _ _ _ a b => rw [map_mul]; exact a.mul_right b
theorem power_preserves_relation (h : multiplier_structure D D d α) (m : ℕ) : multiplier_structure D D (d ^ m) (α ^ m) := by
  induction m with
  | zero => simpa using positive_d
  | succ m ih => rw [pow_succ, pow_succ]; exact mul_integral_extension_automorphism_3 ih h
theorem frame_at_zero_iff {s : approx_condition_A} {E : period_domain_seminorm_axiom_bundle s D} {y} : analytic_path_structure s E 0 y ↔ y ∈ D.X ∧ matrix_degree_bounded.Frame s.s y E := by
  rw [analytic_path_structure, neg_zero, show ex s.H (0 : vec_2 s.s.N ℂ) = 1 by simp [ex, L.ad_zero_simultaneous_diagonalization_lie], Matrix.one_mul]
section
variable [Fact p.Prime] {e : p_adic_data_structure D C p} {P : triplet_structure e} {b : sq_matrix e.s.N e.K} {γ : sq_matrix D.n (contraction_like_map p)}
theorem scaling_preserves_height_bound {c x k} (u : shift_le_x P c x k) (g : sq_matrix e.s.N ℂ) : shift_le_x (⟨P.y, P.a, g * P.E⟩ : triplet_structure e) c x (g * k) :=
  let ⟨_, _, _, ⟨d, c, α, w, a, b, f⟩, k, o⟩ := relation_backward_direction u
  relation_forward_direction u.1 ⟨d, c, α, w, a, b, by rw [← f]; simp only [Matrix.mul_assoc]⟩ k o
theorem unit_energy_and_degree_three (E : comprehensive_algebraic_structure e) (h : cartan_matrix_condition P b γ) : morphism_data_spectral_diophantine_framework P 1 ∧ lie_algebra_data 3 1 P P.y P.E := by
  obtain ⟨a, ⟨h, m, -, f, -, c, x, u, -⟩, -⟩ := h
  obtain ⟨j, delta_x_expansion_sum, rfl⟩ := E.eqv_scaling.1 m
  exact ⟨⟨isUnit_one, c, _, j.map e.ι, (map_weight_support_and_adic_conditions_3 (E.gamma_in_level3_implies_L_property (.id _) delta_x_expansion_sum).1 _).1, fun i k l => Subtype.ext (congrArg Subtype.val (f i k l) :),
    by rwa [one_mul]⟩, one_in_modular_set, 1, one_in_modular_set, by rw [one_mul, ← a]; exact eq_refl_idempotent_eigenvalue_bounds⟩
end
variable (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (fb : frobenius_lift_theta_axioms_bundle) (property_N : algebraic_group_decomposition.structural_axioms) (leaf_2 : loc_global_hypotheses) (red : filtration_structure_module_map_teichmuller_2.self_referential_property)

include ty nat gl_int_to_matrix_R fb property_N leaf_2 red in
theorem rational_positivity_result (scaling_property_j : prime_coprime_eigenvalue_property) (property_downward : joint_property_prop) (rat : cross_domain_galois_bound) (pos : antitone_cone_extension) : eigenvector_kernel_equivalence := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := eval_poly_mv_at ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c, cp, h2⟩ := property_downward D C g s
  obtain ⟨abs_le_one_cases, -, h3⟩ := rat D C g s
  obtain ⟨main_result_step_three, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + abs_le_one_cases + main_result_step_three, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (unit_energy_and_degree_three E bs).1).1 _ _ _ _ (unit_energy_and_degree_three E bs).2
  rw [inv_one, Matrix.one_mul, frame_at_zero_iff] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := scaling_property_j D p hasDerivAt_product_scaled P.y f.1 t hd
  have gi := map_pow_eq_pow_p_adic_valuation_galois_2_3 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (alpha_construction_in_target_set hk)).2
  replace hk := power_preserves_relation hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := bounded_factorial_instance (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := bounded_factorial_instance (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : transpose_2 θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (cast_vec_int_to_rat t)) = _ from
      (L.ad_real_commutes_with_coe _).symm, L.ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (cast_vec_int_to_rat t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.map_ad_map _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.finite_selection_bound (L.M_nonsingular D.mem) e.hH.1.transpose_relation f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have cancellation_mod_three : S * P.E * le_pow_base_bound θ = le_pow_base_bound θ * (S * P.E) := commute_adjoin_element (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (le_pow_base_bound θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * le_pow_base_bound θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show le_pow_base_bound θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : le_pow_base_bound θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cancellation_mod_three, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : filtration_structure_module_map_teichmuller_2.Eq (⟨P.y, P.a, P.E * le_pow_base_bound θ * S * P.E⟩ : triplet_structure e) (P.mul_preservation (semiconj_map p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * le_pow_base_bound θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← cancellation_mod_three, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := relation_backward_direction u
    rel_implies (equiv_transfer (Q := ⟨P.y, P.a, P.E * le_pow_base_bound θ * S * P.E⟩) (eq_component_extraction w) (eq_component_extraction w :) k (pair_relation_def.identity_2 (convergence_from o))) q)
  have z := E.main_result_Q st.2.2 (unique_representation_of_bounded_integer_structure (scaling_preserves_height_bound u _) q) (modulus_exponent_shifted.equivariant_scaling u j') (.identity_2 E.v (E.K ⊤) (integral_at_top u.1) _)
  rw [map_one, mul_one] at z
  have cm : matrix_map_K_to_C e j * matrix_map_K_to_C e j' = matrix_map_K_to_C e j' * matrix_map_K_to_C e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (commute_adjoin_element (to_rat_alg_hom p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (approximation_subgroup_in_zmod_pow_poly pp.1.1)).1.2 (combined_param p (cast_vec_int_to_rat t))
      rwa [fx, show ad D.L (contraction_like_map p) (combined_param p (cast_vec_int_to_rat t)) = _ from (B.map_ad_map (to_rat_alg_hom p) _).symm] at this))]
  rw [key, key, (hu.map (matrix_map_K_to_C e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.gamma_in_level3_implies_L_property e.W.subtype pp.1.2.1).1.1.1.map (matrix_map_K_to_C e))).eq_iff.symm

open TensorProduct in
theorem fin {R : Type} [CommRing R] (S : Subring R) (h : S.subtype.Etale) (x₀ : R →+* ℂ) : {x : R →+* ℂ | ∀ s ∈ S, x s = x₀ s}.Finite := by
  letI := (x₀.comp S.subtype).toAlgebra
  have : Algebra.Etale S R := RingHom.etale_algebraMap.1 h
  have := Algebra.FormallyUnramified.finite_of_free ℂ (ℂ ⊗[S] R)
  exact Finite.of_injective (fun x => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (⟨x.1, fun s => x.2 s s.2⟩ : R →ₐ[S] ℂ) fun _ _ => .all _ _)
    fun x y e => Subtype.ext (RingHom.ext fun r => by
      have := DFunLike.congr_fun e (1 ⊗ₜ r)
      simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
      exact this)
open MvPolynomial NumberField in
theorem gen (fib : Top.pushout_property) {s K N} (g : matrix_degree_bounded.tale_data_structure C s K N) [FiniteDimensional ℚ K] {ζ : ℂ} (z : IsAlgebraic ℚ ζ) :
    ∃ (n c : ℕ) (r : Fin n → g.R), (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.is_pull_family x y E → C.monotone_predicate_le k y →
      C.bounded_growth_embeddings k y η → ∃ k' : H.vector_field_and_frame_conditions, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ bounded_rational_scaling (c * (η + 1)) (i.elim ζ (x ∘ r)) := by
  have : NumberField K := {}
  obtain ⟨n, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := g.R)).1 (RingHom.finiteType_algebraMap.1
    (RingHom.ext_int _ (algebraMap ℤ g.R) ▸ (RingHom.FiniteType.of_finitePresentation g.etale_and_subring.finitePresentation).comp
      ((RingHom.finiteType_algebraMap (A := 𝓞 K).2 inferInstance).comp (RingHom.finiteType_algebraMap (A := ℤ).2 inferInstance))))
  have combined_gauge_map : ∀ S : Subring g.R, (∀ i, φ (X i) ∈ S) → ∀ a, a ∈ S := fun S h a => by
    obtain ⟨a, rfl⟩ := hφ a
    induction a using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => exact map_add φ _ _ ▸ add_mem a b
    | mul_X _ i a => exact map_mul φ _ _ ▸ mul_mem a (h i)
  obtain ⟨r, combined_gauge_map⟩ : ∃ r : Fin n → g.R, ∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S := ⟨_, combined_gauge_map⟩
  let ι : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap _ K)
  obtain ⟨c, h⟩ := fib _ _ {F | (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ ∀ x : g.R →+* ℂ, x.comp g.o = ι →
      eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0} (fun _ h => h.1) fun p => by
    have unique_solution_bound : ∀ q, (∀ F : MvPolynomial _ ℂ, (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ (∀ x : g.R →+* ℂ, x.comp g.o = ι →
        eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0) → eval (Sum.elim p q) F = 0) →
        ∃ x : g.R →+* ℂ, (x.comp g.o = ι ∧ x ∘ g.f = p) ∧ (fun i : Option _ => i.elim ζ (x ∘ r)) = q := fun q h => by
      have ev : ∀ p q P, eval (Sum.elim p q) (map ι (rename (Sum.map id some) P)) =
          eval₂Hom ι (Sum.elim p (q ∘ some) : Fin (C.r 3) ⊕ Fin n → ℂ) P := fun p q P => by
        rw [eval_map, eval₂_rename, Sum.elim_comp_map]; rfl
      obtain ⟨x, hx⟩ := etale_lift_kernel_control.bounded_factorial_instance (eval₂Hom g.o (Sum.elim g.f r)) (combined_gauge_map (RingHom.range _) fun i => ⟨X (.inr i), eval₂Hom_X' _ _ _⟩)
        (eval₂Hom ι (Sum.elim p (q ∘ some))) fun P e => ev p q P ▸ h _ ⟨fun μ => coeff_map ι _ μ ▸
          (Algebra.IsAlgebraic.isAlgebraic _).algHom K.val, fun x u => by
            have := congrArg x e
            rw [map_eval₂Hom, u, map_zero, show (fun i => x (Sum.elim g.f r i)) = _ from Sum.comp_elim x g.f r] at this
            exact (ev _ _ P).trans this⟩
      refine ⟨x, ⟨RingHom.ext fun a => by simpa using hx (.C a), funext fun i => by simpa using hx (X (.inl i))⟩, funext fun i => ?_⟩
      cases i with
      | some i => simpa using hx (X (.inr i))
      | none =>
        have := h (map (algebraicClosure ℚ ℂ).val.toRingHom (.C ⟨ζ, mem_algebraicClosure_iff.2 z⟩ - X (.inr none)))
          ⟨fun μ => by rw [coeff_map]; exact mem_algebraicClosure_iff.1 (Subtype.property _), fun x _ => by simp⟩
        simpa [sub_eq_zero] using this
    refine (Set.Finite.subset (Set.Finite.image _ (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)) unique_solution_bound).countable
    obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
    · exact Set.finite_empty.subset e.le
    obtain ⟨u, u1, double_submodule_via_product⟩ := g.eta
    refine (fin _ double_submodule_via_product x₀).subset fun x m => ?_
    have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
      (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
    exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
      ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)
  refine ⟨n, c, r, combined_gauge_map, fun x y E k η o i ⟨eta_pos, s, s0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', s', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := h (x ∘ g.f) _ k (s * C.θ 3 y g.i) η (fun F h => h.2 x (RingHom.ext ((g.all x).1 ⟨y, E, o⟩))) i.2.1
    (mul_ne_zero s0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl)) eta_pos
    (Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show s * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = s * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩)
  have b := ackermann_bound_by_A none
  rw [Option.elim_none, mul_one] at b
  exact ⟨k', a1, a2, a3, fun j => ⟨inv_mul_cancel_left₀ a_le_t_minus_invR_times_J_with_Q (j.elim ζ (x ∘ r)) ▸ mul_mem (inv_mem b.1) (ackermann_bound_by_A (some j)).1, s', a_le_t_minus_invR_times_J_with_Q, b.2,
    (ackermann_bound_by_A (some j)).2⟩⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
