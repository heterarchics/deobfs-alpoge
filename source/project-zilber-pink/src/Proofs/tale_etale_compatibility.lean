import Proofs.approximation_ring_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism IsLocalRing
open Subring (inclusion)
open evaluation_subspace (matroid_isomorphism differential_matrix_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {p : ℕ} [hp : Fact p.Prime] {v : transcendental_witness p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.quaternion_structure v M R} {δ' : W.quaternion_structure v M' R'} {a : refined_local_solution_data v C s M} {b : refined_local_solution_data v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : vec_2 D.n ℝ} {α : sq_matrix D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
  (A : W.main_axioms_valuation_subring_equivalence H N) (P : W.valuation_subring_properties N v)
include A P

theorem unit_avoidance_subset (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (exists_compl_x : p_adic_completion_uniqueness) (perfect_closure_implies_specialized_data_property : specialized_data_property) (is_adic_complete_of_two_conditions : isomorphism_extension_property_integral_extension_automorphism) (extend_by_default : uniqueness_compatibility_property) (h : compatibility_condition_extension_data_boundedness a δ ι) (r : a.R) (n : ¬ (p : a.R) ∣ r) :
    ∃ a' ∈ W.is_compatible_with_data v M, ∃ η, good_point_structure_analytic_rigidity_jet_transfer a a' r η := by
  obtain ⟨r₀, e⟩ := h.cp.2.2.1 r
  have to_onnf_abbrev := lift_to_localization_away_valuation_etale_compatibility etale_eval2_hom_property δ.to_onnf_abbrev (a := r₀) fun u => n (by simpa using e.add (dvd_map ι u))
  set h_complexity_nn := algebraMap R (Localization.Away r₀) with e₀
  obtain ⟨x, y, t, -⟩ := (perfect_closure_implies_specialized_data_property _ _ _ _ W _ H _ A p v P M R δ).2.2.2 _ h_complexity_nn to_onnf_abbrev 1 fun u =>
    ((Ideal.Quotient.isDomain_iff_prime _).1 to_onnf_abbrev.2.2).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 u))
  obtain ⟨a', ι', h'⟩ := mk A P exists_compl_x is_adic_complete_of_two_conditions (push δ h_complexity_nn to_onnf_abbrev x t)
  obtain ⟨η, e', -⟩ := lift exists_compl_x h a'.exists_compl_x (ι'.comp h_complexity_nn)
  have c : ∀ q, η (ι q) = ι' (h_complexity_nn q) := RingHom.congr_fun e'
  have d := c r₀ ▸ power_divisibility_implies_divisibility η e
  refine ⟨a', lift_zero_mem h', η, joint_condition_transfer A P extend_by_default h' h (h_complexity_nn := h_complexity_nn) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ t => t) e',
    unit_evaluation_implies_divisibility a'.exists_compl_x ((IsLocalization.Away.algebraMap_isUnit r₀).map ι') d, fun q => ?_, fun q u => ?_, fun x y E u => ?_, fun T _ f k u => ?_⟩
  · obtain ⟨q₁, e₁⟩ := h'.cp.2.2.1 q
    obtain ⟨k, q₀, e₂⟩ := IsLocalization.Away.surj r₀ q₁
    refine ⟨ι q₀, k, ?_⟩
    convert ((d.trans (sub_dvd_pow_sub_pow _ _ k)).mul_right q).add (e₁.mul_left (ι' (h_complexity_nn r₀) ^ k)) using 1
    rw [c, e₀, ← e₂, map_mul, map_pow]; ring
  · obtain ⟨q₀, e₁⟩ := h.cp.2.2.1 q
    simpa using e₁.add (dvd_map ι (((etale_eval2_hom_property _ R _ δ.to_onnf_abbrev.1).2.2.2.1 _ h_complexity_nn).2 p (algebra_map_away_etale r₀) δ.to_onnf_abbrev to_onnf_abbrev q₀ (h'.cp.2.2.2 _
      (by simpa [c] using u.sub (power_divisibility_implies_divisibility η e₁)))))
  · have := (h.on _ _ _).1 u
    rw [RingHom.comp_assoc, e'] at this
    exact (h'.on _ _ _).2 this
  · have u₀ : IsUnit ((f.comp ι) r₀) := unit_evaluation_implies_divisibility k u (dvd_sub_comm.1 (power_divisibility_implies_divisibility f e))
    obtain ⟨f', e₁, h_lift_exists⟩ := lift exists_compl_x h' k (IsLocalization.Away.lift r₀ u₀)
    refine ⟨f', relation_B_unique exists_compl_x h k ?_, fun g u => h_lift_exists g (IsLocalization.ringHom_ext (Submonoid.powers r₀) ?_)⟩
    · rw [RingHom.comp_assoc, e', ← RingHom.comp_assoc, e₁, IsLocalization.Away.lift_comp]
    · rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, ← e', ← RingHom.comp_assoc, u]
theorem tale_lift_with_divisibility (exists_compl_x : p_adic_completion_uniqueness) (main_existence_property_ring_hom_extension_gluing : main_existence_property_integral_extension_automorphism_2) (new : global_solution_property) (is_adic_complete_of_two_conditions : isomorphism_extension_property_integral_extension_automorphism) {φ : W.S j →+* R} {g} (etale_and_subring : φ.Etale) (is : matroid_isomorphism (W.P j) W.𝒬 φ g) {x : R →+* v.V}
    (t : W.triplet_structure y (orbit_embedding v (x.comp φ))) : ∃ a ∈ W.is_compatible_with_data v 3, ∃ (ψ : R →+* a.R) (x' : a.R →+* v.V), x'.comp ψ = x ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - ψ r₀) ∧
      (∀ ξ y E, a.is_pull_family ξ y E ↔ W.triplet_structure y ((orbit_embedding v (ξ.comp ψ)).comp φ) ∧ E = g.map (orbit_embedding v (ξ.comp ψ)) * W.E j y) ∧
      ∀ b, a.t b = ψ (φ ((W.P j).t b)) ∧ differential_matrix_data (W.P j) (ψ.comp φ) (g.map ψ) (a.d b) (a.A b) := by
  obtain ⟨Q, _, δ, η, x', rfl, C_times_plus_T_pow, eg, c, rfl, t', k⟩ := (new _ _ _ _ W _ H _ A p v P).2.1 3 j _ (main_existence_property_ring_hom_extension_gluing _ _ _ _ W _ H _ A p v P j).1 _ y R φ g x
    (distance_bound_for_approximants_probabilistic_independence_bounds P (Nat.coprime_one_left p)).2 t etale_and_subring is rfl
  have c' : ∀ r : δ.S, δ.lam r = η (φ ⟨r, C_times_plus_T_pow.le r.2⟩) := fun r => (c ⟨r, _⟩).symm
  obtain ⟨a, ι, h⟩ := mk A P exists_compl_x is_adic_complete_of_two_conditions δ
  obtain ⟨z, rfl, -⟩ := on exists_compl_x P h t'
  refine ⟨a, lift_zero_mem h, ι.comp η, z, rfl, fun r => ?_, fun ξ y E => (h.on ξ y E).trans (and_congr ⟨fun t r => ?_, fun t r => ?_⟩ (by rw [eg]; rfl)),
    fun b => ?_⟩
  · obtain ⟨q, e⟩ := h.cp.2.2.1 r
    obtain ⟨_, m, e'⟩ := k q
    obtain ⟨r₀, rfl⟩ := (sup_le le_rfl fun _ ⟨r, e⟩ => ⟨_, (c' r).symm.trans e⟩ : η.range ⊔ δ.lam.range ≤ η.range) m
    exact ⟨r₀, by simpa using e.add (power_divisibility_implies_divisibility ι e')⟩
  · exact (congrArg (fun z => W.set_indicator_representation y r (ξ (ι z) : ℂ)) (c r)).mpr (t ⟨r.1, _⟩)
  · exact (congrArg (fun z => W.set_indicator_representation y r (ξ (ι z) : ℂ)) (c' r)).mpr (t ⟨r.1, _⟩)
  · have := h.t b
    rwa [← show η.comp φ = δ.φ from RingHom.ext c, eg] at this
theorem inv_sq (sat : localization_property) (h : compatibility_condition_extension_data_boundedness a δ ι) {f} (co : total_variable_type a i f) : ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale := by
  obtain ⟨s1, -, cancellation_mod_three, -⟩ := sat _ _ _ _ W _ H _ A p v P M R δ a ι h
  obtain ⟨F, etale_and_subring, lift_upper_half_plane⟩ := a.etale_and_subring
  set π := Ideal.Quotient.mk (Ideal.span {(p : a.R)})
  let ψ := π.comp (ι.comp δ.φ)
  let f₀ : _ → W.S δ.j := fun l => ⟨_, A.f_in_S_j l⟩
  let κ := W.κ.codRestrict (W.S δ.j) A.kappa_in_S_j
  have r : ∀ l, π (f l) * ψ (f₀ i) = ψ (f₀ l) := fun l => (map_mul π _ _).symm.trans (congrArg π ((cancellation_mod_three f₀ fun _ => rfl).2 i f co l))
  have w_of_EE_identity := (r (W.i δ.j)).trans ((congrArg ψ (Subtype.ext (div_self (A.zeta_one_nonzero _)))).trans (map_one ψ))
  have m : ∀ l, π (f l) ∈ Subring.closure (Set.range fun j => π (f j)) := fun l => Subring.subset_closure ⟨l, rfl⟩
  have complement_wrt_subalgebra_sup := m (W.i δ.j)
  generalize π (f (W.i δ.j)) = w at w_of_EE_identity complement_wrt_subalgebra_sup
  have fl : ∀ l, π (f l) = w * ψ (f₀ l) := fun l => by rw [← r l]; linear_combination (-π (f l)) * w_of_EE_identity
  have val_D_L : ∀ b (T : Subring _), ψ (κ b) ∈ T := fun b T => by
    obtain ⟨z, u⟩ := val_D_L A P b
    have : (p : a.R) ∣ ι (δ.φ (κ b)) - z := by_contra fun n => by
      obtain ⟨x, y, E, t, k⟩ := s1 _ n
      rw [map_sub, map_intCast] at k
      exact p_mem_E v (isUnit_of_dvd_unit (u y _ ((relation_forward_direction h t).lift_zmod_equidistribution_approximation δ.left_right_mul.le (κ b))) k)
    exact ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 this)).trans (map_intCast π z)).symm ▸ intCast_mem T z
  obtain ⟨e, sc⟩ := A.eval2_U_j_scaling δ.j
  let h₀ : W.S δ.j := ⟨_, A.h_in_S_j δ.j⟩
  have mU : w ^ e * ψ h₀ ∈ Subring.closure (Set.range fun j => π (f j)) := by
    rw [show h₀ = eval₂ κ f₀ (W.U δ.j) from Subtype.ext (eval₂_comp_left (W.S δ.j).subtype κ f₀ _).symm, eval₂_comp_left, ← sc]
    exact eval₂_mem (fun _ _ => val_D_L _ _) fun l => (fl l ▸ m l :)
  obtain ⟨-, n', h'⟩ := (A.s_le_t_pow (j := δ.j)).1 le_rfl
  have n1 : (N : a.R ⧸ _) * ψ ⟨_, n'⟩ = 1 := by
    rw [← map_natCast ψ, ← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))
  have h1 : ψ h₀ * ψ ⟨_, h'⟩ = 1 := by rw [← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (A.gen _).2.1))
  have e1 : N * w * (w ^ e * ψ h₀) * ψ (⟨_, n'⟩ * f₀ i ^ (e + 1) * ⟨_, h'⟩) = 1 := by
    have := congrArg (· ^ (e + 1)) w_of_EE_identity
    simp only [map_mul, map_pow, one_pow] at this ⊢
    exact Eq.trans (by ring) ((congrArg₂ (· * ·) (congrArg₂ (· * ·) n1 h1) this).trans (by simp))
  refine ⟨Units.mkOfMulEqOne _ _ e1, mul_mem (mul_mem (natCast_mem _ _) complement_wrt_subalgebra_sup) mU, ?_⟩
  have le := Subring.closure_mono (Set.subset_insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j)))
  have inv_apply_2 : ∀ c c' b, c * c' = N * w * (w ^ e * ψ h₀) → c' ∈ Subring.closure (Set.range fun j => π (f j)) → c * b = 1 →
      b ∈ Subring.closure (insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j))) := fun c c' b u k o => by
    convert mul_mem (le k) (Subring.subset_closure (Set.mem_insert _ _)) using 1
    rw [← u, mul_assoc] at e1
    exact left_inv_eq_right_inv ((mul_comm _ _).trans o) e1
  refine etale_subring_minimal (i := map (Int.castRingHom (ZMod p))) (ψ := ψ) (map_surjective _ ZMod.intCast_surjective) (ringHom_ext' (RingHom.ext_int _ _) fun b => ?_)
    (A.etale_and_subring δ.j).1 etale_and_subring w_of_EE_identity (le complement_wrt_subalgebra_sup) (fun q => Subring.mem_comap.1 (subring_triviality A _ (fun b => Subring.mem_comap.2 (val_D_L b _)) (fun l => ?_) (fun c _ b o u => ?_) q)) fun T u u' => Subring.closure_le.2
      (Set.insert_subset (u' _) (Set.range_subset_iff.2 fun l => (fl l).symm ▸ mul_mem u (u' _)))
  · simp only [RingHom.comp_apply, map_X, lift_upper_half_plane, eval₂Hom_X', (h.t b).1, ψ]
  · exact Subring.mem_comap.2 (r l ▸ mul_mem (le (m l)) (inv_apply_2 w (N * _) _ (by ring) (mul_mem (natCast_mem _ _) mU) w_of_EE_identity) :)
  · have o := (map_mul ψ _ _).symm.trans ((congrArg ψ o).trans (map_one ψ))
    rcases u with rfl | rfl
    · exact inv_apply_2 _ (w * _) _ (by rw [map_natCast]; ring) (mul_mem complement_wrt_subalgebra_sup mU) o
    · exact inv_apply_2 (ψ h₀) (N * w ^ (e + 1)) _ (by ring) (mul_mem (natCast_mem _ _) (pow_mem complement_wrt_subalgebra_sup _)) o
omit A P

theorem embed_inr_to_complex (conn : evaluation_subspace.jacobian_criterion_2) (shift_deriv : ring_homomorphism_transfer) (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (exists_compl_x : p_adic_completion_uniqueness) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (main_existence_property_ring_hom_extension_gluing : main_existence_property_integral_extension_automorphism_2) (perfect_closure_implies_specialized_data_property : specialized_data_property) (new : global_solution_property) (is_adic_complete_of_two_conditions : isomorphism_extension_property_integral_extension_automorphism) (extend_by_default : uniqueness_compatibility_property)
    (sat : localization_property) : main_rank_bound := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  refine ⟨?_, fun g m x y E t => ?_, fun e i y e0 c k => ?_, ?_⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    exact unit_avoidance_subset A P etale_eval2_hom_property exists_compl_x perfect_closure_implies_specialized_data_property is_adic_complete_of_two_conditions extend_by_default h
  · obtain ⟨j, φ, g₀, h⟩ := ok.2.1 g m
    obtain ⟨a, u, ψ, x', e, k, o, c⟩ := tale_lift_with_divisibility A P exists_compl_x main_existence_property_ring_hom_extension_gluing new is_adic_complete_of_two_conditions h.etale_and_subring.1 h.etale_and_subring.2 (x := x) ((h.on _ _ _).1 t).1
    have etale_and_subring : ∀ b, ψ (g.t b) = a.t b := fun b => by rw [(c b).1, (h.t b).1]
    refine ⟨a, u, ψ, x', e, fun b => ⟨etale_and_subring b, congrFun (((conn s _ _ (W.P j) (ψ.comp φ) (A.etale_and_subring j).2.1 (transfer_residue_etale_existence (A.etale_and_subring j).2.2.1 (ψ.comp φ)) _
      (evaluation_subspace.preserved_under_ring_hom_composition_frame_derivation_lift_2 h.etale_and_subring.2.1 ψ)).1 _ (c b).2.1).unique (derivation_extension_composed (h.t b).2 ψ fun r => ?_) (c b).2)⟩, k, fun ξ y E => (o ξ y E).trans (h.on _ _ _).symm⟩
    have z : good_homomorphism_data g.t := (funext fun b => (h.t b).1 : g.t = φ ∘ _) ▸ ((etale_eval2_hom_property _ _ _ (A.etale_and_subring j).1).2.2.2.1 _ φ).1.2 h.etale_and_subring.1
    have := ((shift_deriv _ _ _ z).2 g.d g.dt).2 _ ψ ((a.d b).toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) (fun r r' => by
      simp [mul_comm]) r
    simpa [etale_and_subring, a.dt] using this
  · haveI := residue_field_alg_closed_valuation_etale_compatibility v.V
    haveI := (CharP.charP_iff_prime_eq_zero hp.out).2 (prime_maps_to_zero_residue v)
    obtain ⟨j, ε, t⟩ := (new _ _ _ _ W _ H _ A p v P).1 y ⟨i, c⟩
    have q : ∀ l, residue _ (⟨_, c.2.2.1 l⟩ : v.V) ^ p ^ e = residue _ ⟨_, c.2.2.1 l⟩ := fun l => by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact residue_zero_iff_valuation_lt_one_etale_ring_hom.2 (k l)
    have n := A.theta_nonzero_divisibility_equivariance t.lift_zero_mem t.le
    have r : ∀ l, residue _ (ε ⟨_, A.f_in_S_j l⟩) * residue _ (⟨_, c.2.2.1 (W.i j)⟩ : v.V) = residue _ (⟨_, c.2.2.1 l⟩ : v.V) := fun l =>
      (map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext ((congrArg (· * _) (eval_formula_theta A t (c := ⟨_, A.f_in_S_j l⟩) rfl)).trans (div_mul_div_cancel₀ n))))
    obtain ⟨R, _, φ, g, z, etale_and_subring, is, int_weight_to_lie, frobenius_lift_degree_bound_result⟩ := A.main_matrix_factorization_conclusion j p e hp.out e0 _ ((residue _).comp ε) (subring_triviality A (RingHom.eqLocus ((iterateFrobenius _ p e).comp
      ((residue _).comp ε)) ((residue _).comp ε)) (fun b => by
        obtain ⟨z, u⟩ := val_D_L A P b
        have := (congruent_mod_prime_same_residue (u y _ (t ⟨_, A.kappa_in_S_j b⟩))).trans (map_intCast _ z)
        exact (congrArg (iterateFrobenius _ p e) this).trans ((map_intCast _ z).trans this.symm)) (fun l => by
        have := q l
        rw [← r l, mul_pow, q] at this
        exact mul_right_cancel₀ (right_ne_zero_of_mul (r i ▸ drop_first_variable_ring_hom.2 (by simp [c.2.1]))) this) fun a u b o _ =>
      left_inv_eq_right_inv (a := residue _ (ε a)) ((congrArg (_ * ·) u.symm).trans (by rw [← map_mul, mul_comm, o, map_one]))
        (by rw [RingHom.comp_apply, ← map_mul, ← map_mul, o, map_one, map_one]))
    obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := (lift_zeros_mod_nilpotent _ _ φ etale_and_subring).1 v.V ε z int_weight_to_lie
    obtain ⟨a, u, ψ, x', rfl, w, o, -⟩ := tale_lift_with_divisibility A P exists_compl_x main_existence_property_ring_hom_extension_gluing new is_adic_complete_of_two_conditions etale_and_subring is t
    refine ⟨a, u, x', _, (o _ _ _).2 ⟨t, rfl⟩, fun f => (residue_zero_iff_valuation_lt_one_etale_ring_hom (a := x' f ^ p ^ e - x' f)).1 ?_⟩
    obtain ⟨r₀, w⟩ := w f
    rw [map_sub, map_pow, congruent_mod_prime_same_residue (power_divisibility_implies_divisibility x' w)]
    exact sub_eq_zero.2 (frobenius_lift_degree_bound_result r₀)
  · rintro M a ⟨R, _, δ, ι, h⟩ i f
    exact inv_sq A P sat h

end almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
