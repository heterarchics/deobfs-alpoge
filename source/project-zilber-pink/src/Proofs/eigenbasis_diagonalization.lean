import Proofs.galois_stable_submodule
import Proofs.valuation_ring_lift
import Proofs.lie_algebra_embedding_2
import Proofs.eigenvalue_integer_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.eigenbasis_diagonalization_2
open Matrix almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.L Complex Submodule almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv toroidal_decomposition_data good_submodule_condition growth_param_conditions)

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] (β : Module.Basis I ℂ V) {f : V →ₗ[ℂ] V} {χ : I → ℂ} {y : V} {j : I}
theorem co (h : ∀ k, f (β k) = χ k • β k) (y : V) (k : I) : β.repr (f y) k = χ k * β.repr y k := by
  classical
  exact LinearMap.congr_fun (β.ext (f₁ := β.coord k ∘ₗ f) (f₂ := χ k • β.coord k) fun i => by
    by_cases d : i = k <;> simp [h, d]) y
theorem co_gaussian_formula (h : ∀ k, f (β k) = χ k • β k) {l : ℂ} (e : f y = l • y) (d : β.repr y j ≠ 0) : χ j = l :=
  mul_right_cancel₀ d (by rw [← co β h, e]; simp)
theorem one_point_case_split_teichmuller_lift_aggregation {N : Submodule ℂ V} (h : ∀ k, k ≠ j → ∃ (f : V →ₗ[ℂ] V) (χ : I → ℂ), (∀ k, f (β k) = χ k • β k) ∧ χ j ≠ χ k ∧ ∀ y ∈ N, f y ∈ N)
    (m : y ∈ N) (d : β.repr y j ≠ 0) : β j ∈ N := by
  classical
  obtain ⟨y, m, d, e⟩ : ∃ y ∈ N, β.repr y j ≠ 0 ∧ ∀ k ∈ Finset.univ.erase j, k ≠ j → β.repr y k = 0 := by
    induction Finset.univ.erase j using Finset.induction with
    | empty => exact ⟨y, m, d, nofun⟩
    | insert i s _ ih =>
      obtain ⟨y, m, d, e⟩ := ih
      obtain rfl | z := eq_or_ne i j
      · exact ⟨y, m, d, (Finset.forall_mem_insert _ _ _).2 ⟨fun a => (a rfl).elim, e⟩⟩
      obtain ⟨f, χ, a, b, c⟩ := h i z
      have t : ∀ k, β.repr (f y - χ i • y) k = (χ k - χ i) * β.repr y k := fun k => by simp [co β a, sub_mul]
      exact ⟨_, sub_mem (c y m) (smul_mem _ (χ i) m), t j ▸ mul_ne_zero (sub_ne_zero.2 b) d, (Finset.forall_mem_insert _ _ _).2
        ⟨fun _ => by rw [t, sub_self, zero_mul], fun k u w => by rw [t, e k u w, mul_zero]⟩⟩
  rw [← β.sum_repr y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ z => by
    rw [e k (by simp [z]) z, zero_smul]] at m
  exact (smul_mem_iff _ d).1 m
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℂ}
section
variable (h : D.good_sequence_properties 𝔱 c) (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0)
include a
theorem bilinear_form_vanishes_on_special_set {y} (u : x ∈ cons_bit 𝔱) (w : y ∈ cons_bit 𝔱) : B D.L x y = 0 := bilinear_on_spans (V := ⊥) (fun u d w e => by
  rw [← rational_ad_mul_compat_complex, (a u).1 d w e]; exact funext fun _ => Rat.cast_zero) u w
theorem characterization_of_weight_space_by_bilinear (k : ∀ t ∈ 𝔱, B D.L (A.le_pow_base_bound t) x = 0) : x ∈ cons_bit 𝔱 := lie_algebra_galois_descent.2 fun φ => (a _).2 fun t u => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← linear_map_commutes_matrix_vec, ← ad_rational_lift, show ad D.L ℂ (rational_to_complex_matrix_embedding _ t) *ᵥ x = 0 from k t u, neg_eq_zero]; exact funext fun _ => φ.map_zero
include h
open LieAlgebra in
theorem bound_n_H : ∃ (I : Type) (_ : Fintype I) (β : Module.Basis I ℂ (vec_2 D.n ℂ)) (χ : cons_bit 𝔱 → I → ℂ), (∀ t k, B D.L t.1 (β k) = χ t k • β k) ∧
    ∀ j, β j ∈ cons_bit 𝔱 ∨ ∀ k, k ≠ j → ∃ t, χ t j ≠ χ t k := by
  classical
  letI := left_right_mul D.L ℂ
  letI := la D.L ℂ
  have := membership_implies_lie_property D.L ℂ D.mem
  let H : LieSubalgebra ℂ (vec_2 D.n ℂ) := { cons_bit 𝔱 with lie_mem' := fun u w => (congrArg (· ∈ cons_bit 𝔱) (bilinear_form_vanishes_on_special_set a u w)).mpr (zero_mem _) }
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (bilinear_form_vanishes_on_special_set a x.2 y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => characterization_of_weight_space_by_bilinear a fun t u =>
    (ad_L_anticommutes_with (l := 0) (t := int_to_rat_coe t) (connectedComponentIn_subset _ _ h.1) (real_embed_injective ((real_embed_preserves_ad _ _).trans ((bilinear_form_vanishes_on_special_set a (maps_into_submodule.2 h.2.2)
      (mem_span_iff_x.2 u)).trans (funext fun _ => rfl))))).2 (bilinear_form_vanishes_on_special_set a (mem_span_iff_x.2 u) ((H.mem_normalizer_iff' y).1 m _ (mem_span_iff_x.2 u))))
    H.le_normalizer⟩
  have : IsAddTorsionFree (vec_2 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, β, w, hw⟩ := exists_weight_data b
  refine ⟨I, inferInstance, β, fun t k => ∑ i, w k i * b.baseSupp i t, hw.span_covers_top, fun j => (em (w j = 0)).imp (hw.tor j) fun z k d => ?_⟩
  obtain ⟨i, e⟩ := Function.ne_iff.1 fun e => d (hw.inj j k e z).symm
  obtain ⟨t, u⟩ := base_supp_preimage_exists b (Pi.single i 1)
  exact ⟨t, by simpa [u, Pi.single_apply] using e⟩
end
theorem nat_literal_bound : basis_diagonalization := fun D c 𝔱 ⟨h, a, _⟩ => by
  obtain ⟨I, _, β, χ, e, s⟩ := bound_n_H h a
  have m : D.minimal_sub_object c ≤ 𝔱 := sInf_le h.2
  have y := maps_into_submodule.2 h.2.2
  refine ⟨⟨h.1, span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (a u).1 (m d) w (m f))⟩, ?_, ?_⟩
  · suffices k : ∀ U U', good_submodule_condition c 𝔱 U → good_submodule_condition c 𝔱 U' → {j | β j ∈ cons_bit U} = {j | β j ∈ cons_bit U'} → U ≤ U' from
      Set.Finite.of_finite_image (f := fun U => {j | β j ∈ cons_bit U}) (Set.toFinite _) fun U u U' u' q =>
        (k U U' u u' q).antisymm (k U' U u' u q.symm)
    refine fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => ?_
    rw [← neg_mem_iff, ← ad_y_squared_neg_one h.1 b.2, ← maps_into_submodule, real_embed_preserves_ad]
    refine mem_comap.1 (eval_in_V_pow β fun j d => mem_comap.2 ((s j).elim (fun z => bilinear_form_vanishes_on_special_set a y z ▸ zero_mem _) fun z => ?_))
    exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (one_point_case_split_teichmuller_lift_aggregation β (fun k f => (z k f).elim fun t g => ⟨_, _, e t, g, fun _ => bilinear_on_spans
      (fun r r' w w' => rational_ad_mul_compat_complex (L := D.L) r w ▸ mem_span_iff_x.2 (u.2.1 r r' w w')) t.2⟩) (maps_into_submodule.2 (ad_real_span_closure u.1.1.2.2 w b.1)) d))
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := exists_fun_fin_finrank_span_eq ℂ {z : vec_2 D.n ℂ | (∀ j, IsAlgebraic ℚ (z j)) ∧
    (∀ h ∈ cons_bit 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : sq_matrix D.n ℂ, parabolic_automorphism_structure D.L g → (∀ h ∈ cons_bit 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : vec_2 D.n ℂ | _} = G at f f1 f2 l_fixes_vector_c
  have t : ⊤ ≤ span ℂ G := fun y _ => eval_in_V_pow β fun j _ => (s j).elim (fun z => span_le_iff.2 (fun u d => subset_span (hG.le
    ⟨fun _ => isAlgebraic_rat ℚ _, fun t b => ⟨0, (bilinear_form_vanishes_on_special_set a b (mem_span_iff_x.2 d)).trans (zero_smul _ _).symm⟩,
      fun g _ b => ⟨1, (b _ (mem_span_iff_x.2 d)).trans (one_smul _ _).symm⟩⟩)) z) fun z => by
    have l : ∀ y, (∀ t : cons_bit 𝔱, B D.L t.1 y = χ t j • y) → ∃ r : ℂ, r • β j = y := fun y b => mem_span_singleton.1
      (eval_in_V_pow β fun k d => by_contra fun q => (z k fun o => q (o ▸ mem_span_singleton_self _)).elim fun t g =>
        g (co_gaussian_formula β (e t) (b t) d).symm)
    obtain ⟨y, y0_in_domain_X, one_le_y_x, y2⟩ := unique_solution_bound (E := algebraicClosure ℚ ℂ) (β.ne_zero j)
    obtain ⟨r, rfl⟩ := l y fun t => by
      have := span_le_iff (V := LinearMap.eqLocus ((B D.L).flip y) ((β.coord j ∘ₗ (B D.L).flip (β j)).smulRight y)).2 (fun u d => by
        have o := e ⟨_, mem_span_iff_x.2 d⟩ j
        have := y2 (ad D.L ℂ (A.le_pow_base_bound u) - χ ⟨_, mem_span_iff_x.2 d⟩ j • 1) (fun i k => sub_mem (ad_entry_in_set (fun _ => SubfieldClass.ratCast_mem _ _) i k)
          (mul_mem (mem_algebraicClosure_iff.2 ⟨_, (charpoly_monic _).ne_zero, (ev u).2 ⟨_, β.ne_zero j, o⟩⟩) (by
            by_cases q : i = k <;> simp [one_apply, q]))) (by rw [sub_mulVec, smul_mulVec, one_mulVec]; exact sub_eq_zero.2 o)
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ← b_eq_ad_mul_vec] at this
        simpa [show B D.L (A.le_pow_base_bound u) (β j) = _ from o] using this) t.2
      simpa [e] using this
    refine (smul_mem_iff _ (left_ne_zero_of_smul y0_in_domain_X)).1 (subset_span (hG.le ⟨fun k => mem_algebraicClosure_iff.1 (one_le_y_x k), fun t b =>
      ⟨_, by rw [mulVec_smul, ← b_eq_ad_mul_vec, e ⟨t, b⟩, smul_comm]⟩, fun g g1 g2 => (l (g *ᵥ β j) fun t => ?_).imp fun q o => by
        rw [mulVec_smul, ← o, smul_comm]⟩))
    rw [← mulVec_smul, ← e, b_eq_ad_mul_vec, b_eq_ad_mul_vec, g1.commutator_x, g2 _ t.2]
  subst hG
  refine ⟨(Module.Basis.mk l_fixes_vector_c (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]

variable {α β : sq_matrix D.n ℚ} {d d' p m : ℕ}
theorem den_one_iff_int_mul {n : ℕ} {A : sq_matrix n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : sq_matrix n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem rep_mul_integrable (h : ∀ i j, (d * α i j).den = 1) (h' : ∀ i j, (d' * β i j).den = 1) : ∀ i j, ((d * d' : ℕ) * (α * β) i j).den = 1 :=
  let ⟨a, e⟩ := den_one_iff_int_mul.1 h; let ⟨b, e'⟩ := den_one_iff_int_mul.1 h'
  den_one_iff_int_mul.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem hom_compose (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨parabolic_automorphism_structure.mul h.1 h'.1, fun y a => by
  change map_to_real_x (α * β) *ᵥ y ∈ _
  rw [rat_det_mul, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem mul_integral_extension_automorphism_3 (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' β) : multiplier_structure D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', hom_compose b b', γ' * γ, hom_compose e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨rep_mul_integrable (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ rep_mul_integrable (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem equivalence_product (h : Eqv p m α 1) (h' : Eqv p m β 1) : Eqv p m (α * β) 1 := by
  obtain ⟨⟨k, A, e⟩, k', A', e'⟩ := And.intro h h'
  refine ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A'), ?_⟩
  have : matrix_degree_bounded.map_int_to_rat ((p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A')) =
      (p : ℚ) ^ k' • matrix_degree_bounded.map_int_to_rat A + (p : ℚ) ^ k • matrix_degree_bounded.map_int_to_rat A' + (m : ℚ) • (matrix_degree_bounded.map_int_to_rat A * matrix_degree_bounded.map_int_to_rat A') := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_apply]; push_cast; rfl
  rw [this, smul_add, smul_add, smul_smul (m : ℚ) m, ← smul_mul_smul_comm, smul_comm (m : ℚ), smul_comm (m : ℚ), ← e, ← e',
    smul_mul_smul_comm, smul_smul, smul_smul, mul_comm (_ ^ k'), ← pow_add, ← smul_add, ← smul_add]
  congr 1; noncomm_ring
theorem small (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (v : transcendental_witness p) (pp : p.Prime) {k : ℕ} {A : sq_matrix D.n ℤ} (e : matrix_degree_bounded.map_int_to_rat A = (p : ℚ) ^ k • α)
    (h : ∀ b, prime_ideal_covering_property.set_indicator_representation (matrix_degree_bounded.le_pow_base_bound α) b → b ∈ v.V ∧ ‖b‖ < 1) {b} (o : prime_ideal_covering_property.set_indicator_representation (matrix_degree_bounded.le_pow_base_bound α) b) : b = 0 := by_contra fun z => by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ≠ 0 ∧ prime_ideal_covering_property.set_indicator_representation (matrix_degree_bounded.le_pow_base_bound α) a :=
    ⟨((minpoly ℚ α).rootSet_finite ℂ).toFinset.erase 0, fun _ => by simp [prime_ideal_covering_property.eigenvalue_iff_charpoly_root]⟩
  have w : ∀ σ : LT.A.fixed_weight_structure, ∀ a ∈ T, σ a ∈ T := fun σ a m => let ⟨a0, y, y0_in_domain_X, u⟩ := (hT a).1 m
    (hT _).2 ⟨(map_ne_zero σ).2 a0, S σ y, s_nonzero_preservation y0_in_domain_X, (Top.U.reindexed_product_function σ y).symm.trans ((congrArg (S σ) u).trans (s_smul_compat _ _ _))⟩
  obtain ⟨q, hq⟩ := galois_fixed_by_valuation_approximation a2 (c := ∏ a ∈ T, a) fun σ => (map_prod σ _ _).trans (Finset.prod_equiv σ.toEquiv
    (fun a => ⟨w σ a, fun m => σ.symm_apply_apply a ▸ w σ.symm _ m⟩) fun _ _ => rfl)
  have d := prime_ideal_covering_property.coprime_denominator_is_trivial (q := p) (hq ▸ prod_mem fun a m => let ⟨_, y, y0_in_domain_X, u⟩ := (hT a).1 m
    ⟨k, prime_ideal_covering_property.eval_eq_aeval_int (A := A) ⟨y, y0_in_domain_X, by
      rw [mul_smul, ← u, ← smul_mulVec]
      exact congrArg (· *ᵥ y) (Matrix.ext fun i j => by simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))⟩⟩)
    (pp.coprime_iff_not_dvd.2 fun ⟨s, u⟩ => pp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1
      (prime_ideal_covering_property.val_phi_one v.V pp v.lt (by
        rw [show (q.num : ℂ) = p * (s * q) by rw [← mul_assoc, ← Nat.cast_mul, ← u]; exact_mod_cast q.den_mul_eq_num.symm, map_mul]
        exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 (mul_mem (natCast_mem _ s)
          (hq ▸ prod_mem fun a m => (h a ((hT a).1 m).2).1)))).trans_lt v.lt))) ⟨s, u⟩)).symm
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hq
  have := Finset.prod_induction_nonempty (fun a => a) (‖·‖ < 1) (fun a a' u u' => (norm_mul a a').trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) u u'.le)) ⟨b, (hT b).2 ⟨z, o⟩⟩ fun a m => (h a ((hT a).1 m).2).2
  rw [← hq, norm_intCast] at this
  exact Finset.prod_ne_zero_iff.2 (fun a m => ((hT a).1 m).1)
    (hq.symm.trans (Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))))
theorem lift_mul_invariance (h : c ∈ D.X) (g : parabolic_automorphism_structure D.L α) (i : α * β = 1) {l s : ℂ} (x0 : x ≠ 0) (e : matrix_degree_bounded.le_pow_base_bound α *ᵥ x = l • x)
    (f : B D.L (unit_conjugate c) x = s • x) : ‖l‖ = 1 := by_contra fun z => by
  have k : ∀ (y : vec_2 D.n ℂ) (l' : ℂ), matrix_degree_bounded.le_pow_base_bound α *ᵥ y = l' • y → ‖l'‖ = ‖l‖ → x ⬝ᵥ transpose_relation D.L ℂ *ᵥ y = 0 := fun y l' e' q => by_contra fun d => by
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ y) (parabolic_automorphism_structure.transpose_relation (g := matrix_degree_bounded.le_pow_base_bound α) (g' := matrix_degree_bounded.le_pow_base_bound β) (Top.U.intertwines_ad.bounded_of_le ℂ g)
      ((Top.U.matrix_map_rat_cast_mul _ _).symm.trans (i ▸ Top.U.matrix_map_rat_cast_one)))
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec x, vecMul_transpose, e, e', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    have := congrArg norm this
    rw [norm_mul, q, norm_one] at this
    exact z (by nlinarith [norm_nonneg l])
  have a : x ∈ span ℂ {x, S A.matrix_conjugate x} ∧ S A.matrix_conjugate x ∈ span ℂ {x, S A.matrix_conjugate x} := ⟨subset_span (.inl rfl), subset_span (.inr rfl)⟩
  refine x0 (Q_to_B (L := D.L) (J := c) (W := span ℂ {x, S A.matrix_conjugate x}) (connectedComponentIn_subset _ _ h) (fun w b => ?_) (fun w b => ?_)
    x a.1 fun w b => ?_) <;> obtain ⟨r, r', rfl⟩ := mem_span_pair.1 b
  · rw [map_add, s_smul_compat, s_smul_compat, s_conj_involution]
    exact add_mem (smul_mem _ _ a.2) (smul_mem _ _ a.1)
  · rw [map_add, map_smul, map_smul, f, ← s_fixes_real, ← s_preserves_b, f, s_smul_compat]
    exact add_mem (smul_mem _ _ (smul_mem _ _ a.1)) (smul_mem _ _ (smul_mem _ _ a.2))
  · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, k x l e rfl, k (S A.matrix_conjugate x) _
      ((Top.U.reindexed_product_function A.matrix_conjugate x).symm.trans ((congrArg (S A.matrix_conjugate) e).trans (s_smul_compat _ _ _))) (norm_star l), smul_zero, smul_zero, add_zero]
theorem countable_subfield_to_p_adic_multiplicativity (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) : p_adic_multiplicativity_property_valuation_frobenius_approximation := fun D c 𝔱 b => by
  obtain ⟨-, -, e, -, he⟩ := nat_literal_bound D c 𝔱 b
  have le : span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 D.n ℝ))) ≤ cons_bit 𝔱 := span_le.2 (Set.image_subset_iff.2 fun _ => maps_into_submodule.2)
  refine ⟨⟨smul_mem _ _ (subset_span ⟨c, b.1.2.2, rfl⟩), fun x l x0 q => ?_⟩, fun p v m h h' δ δ' pp two_pow_le_ack_three c1 c2 t t' => ?_⟩
  · rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ← eq_inv_smul_iff₀ I_ne_zero, smul_smul] at q
    obtain ⟨k, -, u⟩ := span_covers_top (connectedComponentIn_subset _ _ b.1.1) x0 q
    exact ⟨-k, by rw [inv_mul_eq_iff_eq_mul₀ I_ne_zero, ← mul_assoc, I_mul_I] at u; simp [u]⟩
  have k : ∀ {h δ}, centralizing_element 𝔱 h → toroidal_decomposition_data v 𝔱 m h δ → ∃ (κ : _ → ℤ) (l : _ → ℂ), (∀ i, ad D.L ℂ h *ᵥ e i = (κ i : ℂ) • e i) ∧
      (∀ i, matrix_degree_bounded.le_pow_base_bound δ *ᵥ e i = l i • e i) ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ κ i := fun {h δ} c1 t => by
    choose s hs using fun i => (he i).1 h (le c1.1)
    choose κ hκ using fun i => c1.2 _ _ (e.ne_zero i) (hs i)
    choose l hl using fun i => (he i).2 (matrix_degree_bounded.le_pow_base_bound δ) (Top.U.intertwines_ad.bounded_of_le ℂ t.1.choose_spec.2.1.1) fun w u =>
      span_le_iff (V := LinearMap.eqLocus (matrix_degree_bounded.le_pow_base_bound δ).mulVecLin .id).2 (fun a o => (Top.U.matrix_rat_cast_vec_mul δ a).trans (congrArg _ (t.2.1 a o))) u
    exact ⟨κ, l, fun i => hκ i ▸ hs i, hl, fun i => t.2.2.2 _ _ _ (e.ne_zero i) (hκ i ▸ hs i) (hl i)⟩
  obtain ⟨⟨κ, l, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩, κ', l', k1', action_intertwines_real, h3_left⟩ := And.intro (k c1 t) (k c2 t')
  have p0 : v.V.valuation p ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 pp.ne_zero)
  have ex : ∀ x : vec_2 D.n ℂ, x ≠ 0 → ∃ i, e.repr x i ≠ 0 := fun x x0 => Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 x0)
  obtain ⟨⟨⟨j, t1⟩, t2, sum_bounded_by_next_growth, -⟩, ⟨j', nz_witness⟩, h_t_prop_2, h_bound_92, -⟩ := And.intro t t'
  refine ⟨⟨⟨j + j', pow_add p j j' ▸ mul_integral_extension_automorphism_3 t1 nz_witness⟩, fun a o => by rw [← mulVec_mulVec, h_t_prop_2 a o, t2 a o], equivalence_product sum_bounded_by_next_growth h_bound_92,
    fun x r s x0 q q' => ?_⟩, ?_⟩
  · obtain ⟨i, d⟩ := ex x x0
    have a1 := co_gaussian_formula e (f := (ad D.L ℂ (h + h')).mulVecLin) (χ := fun i => (κ i + κ' i : ℤ)) (fun i => by
      rw [mulVecLin_apply, ad_additive_adjoint_structure_constants, add_mulVec, matrix_right_inverse, k1', Int.cast_add, add_smul]) q d
    have a2 := co_gaussian_formula e (f := (matrix_degree_bounded.le_pow_base_bound (δ * δ')).mulVecLin) (χ := fun i => l' i * l i) (fun i => by
      rw [mulVecLin_apply, show matrix_degree_bounded.le_pow_base_bound (δ * δ') = matrix_degree_bounded.le_pow_base_bound δ * matrix_degree_bounded.le_pow_base_bound δ' from Top.U.matrix_map_rat_cast_mul _ _, ← mulVec_mulVec, action_intertwines_real, mulVec_smul, matrix_left_inverse,
        smul_smul]) q' d
    rw [← a2, ← Int.cast_injective a1, map_mul, unit_shift_lemma, h3_left, zpow_add₀ p0, mul_comm]
  rintro ⟨m, rfl⟩ rfl
  obtain rfl : κ = κ' := funext fun i => Int.cast_injective (smul_left_injective ℂ (e.ne_zero i) ((matrix_right_inverse i).symm.trans (k1' i)))
  choose s hs using fun i => (he i).1 _ (maps_into_submodule.2 b.1.2.2)
  obtain ⟨⟨-, g, β, -, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩, -, g', β', -, -, h_kernel_nonzero_9, -⟩ := And.intro t1 nz_witness
  have u := fun i => lift_mul_invariance b.1.1 g.1 inv_gamma_mul_eq_one (e.ne_zero i) (matrix_left_inverse i) (hs i)
  have u' := fun i => lift_mul_invariance b.1.1 g'.1 h_kernel_nonzero_9 (e.ne_zero i) (action_intertwines_real i) (hs i)
  have p_adic_prime_nonzero : ∀ i, l i ≠ 0 := fun i => norm_ne_zero_iff.1 ((u i).trans_ne one_ne_zero)
  have q : ∀ i, matrix_degree_bounded.le_pow_base_bound ((3 : ℚ)⁻¹ • (β * (δ' - δ))) *ᵥ e i = ((3 : ℂ)⁻¹ * (l' i / l i - 1)) • e i := fun i => by
    have := congrArg (Top.U.map_int_poly_to_rat ℂ β *ᵥ ·) (show Top.U.map_int_poly_to_rat ℂ δ *ᵥ _ = _ from matrix_left_inverse i)
    simp only [mulVec_mulVec, ← Top.U.matrix_map_rat_cast_mul, i_two_ge_one, Top.U.matrix_map_rat_cast_one, one_mulVec, mulVec_smul] at this
    rw [show matrix_degree_bounded.le_pow_base_bound ((3 : ℚ)⁻¹ • (β * (δ' - δ))) = (3 : ℂ)⁻¹ • (Top.U.map_int_poly_to_rat ℂ β * (matrix_degree_bounded.le_pow_base_bound δ' - matrix_degree_bounded.le_pow_base_bound δ)) from Matrix.ext fun i j => by
      simp [mul_apply, Top.U.map_int_poly_to_rat], smul_mulVec, ← mulVec_mulVec, sub_mulVec, matrix_left_inverse, action_intertwines_real, ← sub_smul, mulVec_smul,
      (eq_inv_smul_iff₀ (p_adic_prime_nonzero i)).2 this.symm, smul_smul, smul_smul, mul_assoc, ← div_eq_mul_inv, sub_div, div_self (p_adic_prime_nonzero i)]
  obtain ⟨⟨r, A, eA⟩, ⟨r', A', bound_via_sequence_A⟩, C, inverse_twelve_k_sq⟩ := And.intro sum_bounded_by_next_growth (And.intro h_bound_92 (den_one_iff_int_mul.1 fun i j => (iterate_three_eq_compose j i).2))
  have z := fun i => small a2 v pp (k := j + (r + r')) (A := C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) (by
    have : matrix_degree_bounded.map_int_to_rat (C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) = C.map (Int.castRingHom ℚ) *
        ((3 : ℚ)⁻¹ • ((p : ℚ) ^ r • ((3 * m : ℕ) : ℚ) • matrix_degree_bounded.map_int_to_rat A' - (p : ℚ) ^ r' • ((3 * m : ℕ) : ℚ) • matrix_degree_bounded.map_int_to_rat A)) := by
      refine (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg _ (Matrix.ext fun i j => ?_))
      simp only [map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eq_intCast]; push_cast; ring
    rw [this, inverse_twelve_k_sq, ← eA, ← bound_via_sequence_A, smul_smul, smul_smul, mul_comm (_ ^ r'), ← smul_sub, sub_sub_sub_cancel_right, smul_smul,
      smul_mul_smul_comm, smul_smul]
    congr 1; push_cast; ring) (fun a ⟨x, x0, o⟩ => by
      obtain ⟨i, d⟩ := ex x x0
      rw [← co_gaussian_formula e (f := mulVecLin _) q o d]
      refine ⟨mul_mem ((v.V.valuation_le_one_iff _).1 ?_) (sub_mem ((v.V.valuation_le_one_iff _).1 ?_) (one_mem _)), ?_⟩
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (not_lt.1 fun w => two_pow_le_ack_three ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1
          (Int.natCast_dvd_natCast.1 (prime_ideal_covering_property.val_phi_one v.V pp v.lt (by exact_mod_cast w)))))
      · rw [map_div₀, unit_shift_lemma, h3_left, div_self (zpow_ne_zero _ p0)]
      · have := norm_sub_le (l' i / l i) 1
        rw [norm_div, u, u', norm_one] at this
        rw [norm_mul, norm_inv, Complex.norm_ofNat]; linarith) ⟨_, e.ne_zero i, q i⟩
  have : (matrix_degree_bounded.le_pow_base_bound δ).mulVecLin = (matrix_degree_bounded.le_pow_base_bound δ').mulVecLin := e.ext fun i => by
    rw [mulVecLin_apply, mulVecLin_apply, matrix_left_inverse, action_intertwines_real, (div_eq_one_iff_eq (a := l' i) (p_adic_prime_nonzero i)).1 (by simpa [sub_eq_zero] using z i)]
  exact map_injective Rat.cast_injective (ext_iff_mulVec.2 (LinearMap.congr_fun this))
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.eigenbasis_diagonalization_2
