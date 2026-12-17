import Proofs.frobenius_adic_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G approx_condition_A unit_separated_ring)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : sq_matrix n A}
variable {φ : A →+* A} {u : sq_matrix n A}

open Classical in
def identity_lift_in_equivalence_class (H : graded_structure n l) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) (g : sq_matrix n A) : sq_matrix n A := of fun i j => if H.wt i - H.wt j ∈ Λ then 0 else g i j
theorem mask_eq_zero_iff : identity_lift_in_equivalence_class H Λ g = 0 ↔ g ∈ approx_condition_A H A Λ := by
  classical exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => ite_eq_left_iff)
theorem map_commutes_congruence_adic_lifting (f : A →+* B) : identity_lift_in_equivalence_class H Λ (g.map f) = (identity_lift_in_equivalence_class H Λ g).map f := Matrix.ext fun _ _ => by simp [identity_lift_in_equivalence_class, apply_ite f]
theorem pi_single_map_eq_comp (f : A →+* B) (i : Fin n) : (Pi.single i 1 : vec_2 n B) = f ∘ Pi.single i 1 := funext fun j => by
  simp [Pi.single_apply]
def single_finsupp_probabilistic_independence_bounds (H : graded_structure n l) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) (A : Type) [CommRing A] (g : sq_matrix n A) : Option (Option (Fin n)) → sq_matrix n A
  | none => identity_lift_in_equivalence_class H Λ g
  | some none => gᵀ * transpose_relation H.L A * g - transpose_relation H.L A
  | some (some i) => g * ad H.L A (Pi.single i 1) - ad H.L A (g *ᵥ Pi.single i 1) * g
theorem def_option_cascade_map_commutes (f : A →+* B) (s) : single_finsupp_probabilistic_independence_bounds H Λ B (g.map f) s = (single_finsupp_probabilistic_independence_bounds H Λ A g s).map f := by
  rcases s with _ | _ | i
  · exact map_commutes_congruence_adic_lifting f
  · rw [single_finsupp_probabilistic_independence_bounds, single_finsupp_probabilistic_independence_bounds, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, ring_hom_map_identity_matrix, transpose_map]
  · rw [single_finsupp_probabilistic_independence_bounds, single_finsupp_probabilistic_independence_bounds, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, pi_single_map_eq_comp f, phi_mul_vec_compat, map_ad_map, map_ad_map]
theorem option_cascade_vanishes_iff (γ : unit_separated_ring H A) : (∀ s, single_finsupp_probabilistic_independence_bounds H Λ A g s = 0) ↔ weight_condition_and_lattice_diff H Λ g := by
  refine ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 ?_, algebraic_group_decomposition.of_commute_condition fun i => sub_eq_zero.1 (h (some (some i)))⟩,
    centralizer_iff_commutes_with_diagonals.1 (mask_eq_zero_iff.1 (h none))⟩, fun a s => ?_⟩
  · have := γ.transpose_relation
    rw [← sub_eq_zero.1 (h (some none)), det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  rcases s with _ | _ | i
  exacts [mask_eq_zero_iff.2 (centralizer_iff_commutes_with_diagonals.2 a.2), sub_eq_zero.2 (L.parabolic_automorphism_structure.transpose_relation a.1.2 (mul_nonsing_inv _ (bounded_det_F a))), sub_eq_zero.2 (a.1.2 _)]
def def_adjoint_commutator (H : graded_structure n l) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) (A : Type) [CommRing A] (g : sq_matrix n A) : Option (Fin n) → sq_matrix n A
  | none => identity_lift_in_equivalence_class H Λ g
  | some i => ad H.L A (g *ᵥ Pi.single i 1) - (g * ad H.L A (Pi.single i 1) - ad H.L A (Pi.single i 1) * g)
theorem adjoint_commutator_map_commutes (f : A →+* B) (s) : def_adjoint_commutator H Λ B (g.map f) s = (def_adjoint_commutator H Λ A g s).map f := by
  rcases s with _ | i
  · exact map_commutes_congruence_adic_lifting f
  · rw [def_adjoint_commutator, def_adjoint_commutator, Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, pi_single_map_eq_comp f, phi_mul_vec_compat,
      map_ad_map, map_ad_map]
theorem adjoint_commutator_additive (s) : def_adjoint_commutator H Λ A (g + g') s = def_adjoint_commutator H Λ A g s + def_adjoint_commutator H Λ A g' s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [def_adjoint_commutator, identity_lift_in_equivalence_class, ite_add_ite]
  · simp only [def_adjoint_commutator, add_mulVec, L.ad_additive_adjoint_structure_constants]; noncomm_ring
theorem adjoint_commutator_smul (π : A) (s) : def_adjoint_commutator H Λ A (π • g) s = π • def_adjoint_commutator H Λ A g s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [def_adjoint_commutator, identity_lift_in_equivalence_class]
  · simp only [def_adjoint_commutator, smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem adjoint_commutator_vanishes_iff (γ : unit_separated_ring H A) : (∀ s, def_adjoint_commutator H Λ A g s = 0) ↔ ∃ y ∈ algebraic_group_decomposition.vanishing_submodule_algebraic_group_decomposition H A Λ, g = ad H.L A y := by
  refine ⟨fun h => ?_, fun ⟨y, a, e⟩ s => ?_⟩
  · obtain ⟨y, rfl⟩ := γ.tohypothesis_structure_nonzero_weights.ad_surjective fun i => sub_eq_zero.1 (h (some i))
    exact ⟨y, fun _ => γ.tohypothesis_structure_nonzero_weights.support_function_set (mask_eq_zero_iff.1 (h none)), rfl⟩
  subst e
  rcases s with _ | i
  exacts [mask_eq_zero_iff.2 (algebraic_group_decomposition.ad_vanishing_in_weight_support a), sub_eq_zero.2 (L.ad_antisymmetry_lie_algebra_adjoint_properties _ _)]
theorem good_map_inter {π : A} (z : π * π = 0) : weight_condition_and_lattice_diff H Λ (1 + π • g) ↔ ∀ s, def_adjoint_commutator H Λ A (π • g) s = 0 := by
  have t : ∀ i, ad H.L A ((1 + π • g) *ᵥ Pi.single i 1) * (1 + π • g) - (1 + π • g) * ad H.L A (Pi.single i 1) =
      def_adjoint_commutator H Λ A (π • g) (some i) := fun i => by
    have : ad H.L A ((π • g) *ᵥ Pi.single i 1) * π • g = 0 := by rw [smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_smul_comm, z, zero_smul]
    rw [def_adjoint_commutator, add_mulVec, one_mulVec, L.ad_additive_adjoint_structure_constants, add_mul, mul_add (ad H.L A (_ *ᵥ _)), this]; noncomm_ring
  have o : (1 : sq_matrix n A) ∈ approx_condition_A H A Λ := centralizer_iff_commutes_with_diagonals.2 one_weight_support_and_adic_conditions.2
  refine ⟨fun a s => ?_, fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := 1 - π • g) ?_),
    algebraic_group_decomposition.of_commute_condition fun i => (sub_eq_zero.1 ((t i).trans (h _))).symm⟩, centralizer_iff_commutes_with_diagonals.1 (add_mem o (mask_eq_zero_iff.1 (h none)))⟩⟩
  · rcases s with _ | i
    exacts [mask_eq_zero_iff.2 ((Submodule.add_mem_iff_right _ o).1 (centralizer_iff_commutes_with_diagonals.2 a.2)), (t i).symm.trans (sub_eq_zero.2 (a.1.2 _).symm)]
  · rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, z, zero_smul, add_zero, add_sub_cancel_right]
theorem sub_bot_is_bot : witt_trunc_lift p 0 0 g = g := by simp [witt_trunc_lift]
theorem frobenius_lift_one : witt_trunc_lift p k 1 g = 1 + (p : A) ^ k • g := by simp [witt_trunc_lift]
theorem frobenius_lift_mod_predicates (P : p_adic_complete_regular p A) : weight_condition_and_lattice_diff H Λ ((witt_trunc_lift p (k + 1) 1 g).map (mk (span {(p : A) ^ (k + 1 + 1)}))) ↔
    ∀ s, def_adjoint_commutator H Λ _ (g.map (mk (project_onto_lie_g p A))) s = 0 := by
  have e : ∀ j, (p : A ⧸ span {(p : A) ^ (k + 1 + 1)}) ^ j = mk _ ((p : A) ^ j) := fun j => by rw [map_pow, map_natCast]
  rw [witt_trunc_lift_map, frobenius_lift_one, good_map_inter (by
    rw [← pow_add, e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega))))]
  refine forall_congr' fun s => ?_
  rw [adjoint_commutator_smul, adjoint_commutator_map_commutes, adjoint_commutator_map_commutes, e, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => Ideal.Quotient.eq_zero_iff_mem.trans ((regular_element_span_power_iff P.1).trans Ideal.Quotient.eq_zero_iff_mem.symm)
theorem bounded_homogeneous_vanishing (ex : etale_mod_p_lifting) (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (γ : unit_separated_ring H A) (P : p_adic_complete_regular p A) (l : Lift p φ) (a : weight_condition_and_lattice_diff H Λ u) (o : has_relatively_compact_range p (k + 1) u 1) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : sq_matrix n B), structure_factorization_bound p H Λ φ u (k + 1) (k + 1 + 1) i ψ h := by
  obtain ⟨w, rfl⟩ := adjugate_identity_with_exponential.1 o
  rw [← frobenius_lift_one] at a ⊢
  have x : ∀ {T : Type} [CommRing T] (y : A →+* T), (p : T) = 0 → ∀ s, def_adjoint_commutator H Λ T (w.map y) s = 0 := fun y z s =>
    (adjoint_commutator_map_commutes (g := w.map (mk (project_onto_lie_g p A))) (Ideal.Quotient.lift _ y (smul_zero_is_zero z y)) s).trans (by
      rw [(frobenius_lift_mod_predicates P).1 (map_weight_support_and_adic_conditions_3 a _), Matrix.map_zero _ (map_zero _)])
  refine rel (c := 1) ex el hp γ P l (def_adjoint_commutator H Λ) (fun _ _ _ _ f _ => adjoint_commutator_map_commutes f) (w := w) (one_mul 1) (fun T _ y v z h s => ?_)
    (fun T _ y v => adjugate_identity_with_exponential.2 ⟨(p : T) ^ k • (v * w.map y), ?_⟩) (fun T _ v _ => frobenius_lift_mod_predicates) (fun T _ => by simpa using congruence_mod_p_k_reflexive)
    fun F _ _ f z => ?_
  · rw [map_one_eq_one_congruence_adic_lifting, mul_one, adjoint_commutator_additive, h, x y z, add_zero]
  · rw [witt_trunc_lift_map]; simp only [frobenius_lift_one, map_one_eq_one_congruence_adic_lifting, mul_one, one_mul, mul_add, add_mul, smul_mul_smul_comm]; module
  obtain ⟨y, s, e⟩ := (adjoint_commutator_vanishes_iff (γ.map f)).1 (x f z)
  choose t ht using fun i => galois_finite_quotient_fixed_field hp (y i)
  refine ⟨_, (adjoint_commutator_vanishes_iff (γ.map f)).2 ⟨t, fun i b => (ht i).2 (s i b), rfl⟩, ?_, by simpa [frobenius_lift_one, z] using one_mem _⟩
  rw [map_one_eq_one_congruence_adic_lifting, mul_one, e]
  exact (congrArg (· + _) (map_ad_map (frobenius_ring_hom hp z) t).symm).trans ((L.ad_additive_adjoint_structure_constants _ _).symm.trans (congrArg _ (funext fun i => (ht i).1)))
def morphism_data_spectral_diophantine_framework (H : graded_structure n l) (c : ℕ) : Prop := ∀ Λ (p : ℕ) (F : Type) [Field F] [IsAlgClosed F], p.Prime → (p : F) = 0 →
  IsUnit (c.factorial : F) → ∀ g ∈ G H Λ (⊤ : Subring F), ∃ h ∈ G H Λ (⊤ : Subring F), h * g = h.map (· ^ p)
theorem symplectic_subring_embedding (h : algebraic_group_decomposition.structural_axioms) (h' : algebraic_group_decomposition.frobenius_twist_conjugation) (σ : algebraic_group_decomposition.Std H) : ∃ c, 0 < c ∧ minimal_idempotent_structure H c ∧ morphism_data_spectral_diophantine_framework H c := by
  obtain ⟨c, c0, κ⟩ := conditional_select h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := local_ring_adic_complete F; have := residue_field_of_alg_closed_is_alg_closed_congruence_adic_lifting F
  obtain ⟨h, b, e⟩ := a Λ F (frobenius_ring_hom hp z) p 1 hp.two_le (integral_at_top (factorial_le_tower_exp (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (one_weight_support_and_adic_conditions (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
theorem inductive_ring_extension_step_construction (ex : etale_mod_p_lifting) (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (hc : c < p) (κ : minimal_idempotent_structure H c) (p_lifts_to_ring : morphism_data_spectral_diophantine_framework H c) (P : p_adic_complete_regular p A) (l : Lift p φ)
    (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u) (o : henselian_generic_fiber_condition H u) (k : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : sq_matrix n B), structure_factorization_bound p H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) φ u 0 (k + 1) i ψ h := by
  have v := factorial_unit_in_local_ring hp hc (twisted_discriminant P)
  have γ := (κ.parameterized_level_map A v).1
  induction k with
  | zero =>
    refine rel (c := 0) ex el hp γ P l (single_finsupp_probabilistic_independence_bounds H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ)) (fun _ _ _ _ f _ => def_option_cascade_map_commutes f) (w := 0) (mul_nonsing_inv _ (bounded_det_F a))
      (fun T _ y x _ h => ?_) (fun T _ y x => ?_) (fun T _ x γ _ => ?_) (fun T _ => congruence_mod_p_zero_trivial) fun F _ _ f z => ?_
    · rw [Matrix.map_zero _ (map_zero y), add_zero]
      exact (option_cascade_vanishes_iff (γ.map y)).2 (bounded_mul_F ((option_cascade_vanishes_iff (γ.map y)).1 h) (map_weight_support_and_adic_conditions_3 a y))
    · rw [Matrix.map_zero _ (map_zero y), add_zero, sub_bot_is_bot, sub_bot_is_bot]; exact congruence_mod_p_k_reflexive
    · rw [sub_bot_is_bot, zero_add, pow_one, option_cascade_vanishes_iff (γ.map (mk _))]
    have δ := κ.parameterized_level_map F (factorial_isUnit_map v f)
    obtain ⟨h, b, e⟩ := p_lifts_to_ring _ p F hp z (factorial_isUnit_map v f) _ (inverse_in_group δ.1.tohypothesis_structure_nonzero_weights (tag_of δ.1 δ.2 (o.2 F f) (map_weight_support_and_adic_conditions_3 a f)))
    exact ⟨h, (option_cascade_vanishes_iff δ.1).2 (group_G_member_satisfies_weight_condition_and_lattice_diff δ.1.tohypothesis_structure_nonzero_weights b), by
      rw [Matrix.map_zero _ (map_zero f), add_zero, ← e, nonsing_inv_mul_cancel_right _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 a f))],
      by rw [sub_bot_is_bot]; exact algebraic_group_decomposition.G_monotone_in_Lambda le_top b⟩
  | succ k ih =>
    obtain ⟨B, _, i, ψ, h, b⟩ := ih
    have e := nonsing_inv_mul_cancel_right h (h.map ψ * u.map i) (bounded_det_F b.aut)
    obtain ⟨B', _, i', ψ', h', b'⟩ := bounded_homogeneous_vanishing ex el hp (γ.map i) b.pad b.p_lifts_to_ring (bounded_mul_F (bounded_mul_F (map_weight_support_and_adic_conditions_3 b.aut ψ) (map_weight_support_and_adic_conditions_3 a i)) (action_inverse_id b.aut))
      (congruence_mod_p_k_cancellation (bounded_det_F b.aut) (by rw [e, one_mul]; exact b.eq))
    exact ⟨B', _, _, _, _, b.comp el hp b' e⟩

theorem base_change_lifting_under_hypotheses (h : algebraic_group_decomposition.structural_axioms) (h' : algebraic_group_decomposition.frobenius_twist_conjugation) (ex : etale_mod_p_lifting) (el : formal_etale_algebraic_uniqueness) : base_change_lifting := fun _ _ _ σ => let ⟨c, c0, κ, p_lifts_to_ring⟩ := symplectic_subring_embedding h h' σ
  ⟨c, c0, fun _ p _ hp hc _ A _ φ u k P l a o => by
    rcases k with _ | k
    · exact ⟨A, _, .id A, φ, 1, P, identity_is_lift, .id A, fun Q q _ => ⟨Q, q, Q.comap_id⟩, l, rfl, one_weight_support_and_adic_conditions, congruence_mod_p_zero_trivial,
        fun _ _ _ y _ _ _ _ _ _ => ⟨y, ⟨rfl, congruence_mod_p_zero_trivial⟩, fun _ z => z.1⟩⟩
    obtain ⟨B, _, i, ψ, h, b⟩ := inductive_ring_extension_step_construction ex el hp hc κ p_lifts_to_ring P l a o k
    refine ⟨B, _, i, ψ, h, b.pad, b.etale_and_subring, b.fin, fun Q q m => ?_, b.p_lifts_to_ring, b.mapped_G_satisfies_condition, b.aut, b.eq,
      fun T _ χ y ε P l c a => b.un T χ y ε P l c a congruence_mod_p_zero_trivial⟩
    obtain ⟨F, _, _, f, rfl⟩ := exists_shift_adjusting Q q
    obtain ⟨f, rfl, -⟩ := b.surjectivity_alpha F f ((map_natCast f p).symm.trans m)
    exact ⟨_, RingHom.ker_isPrime f, rfl⟩⟩

end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
