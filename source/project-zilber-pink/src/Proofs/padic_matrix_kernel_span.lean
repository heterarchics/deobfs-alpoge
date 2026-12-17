import Proofs.padic_matrix_rank
import Proofs.p_adic_matrix_limit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
open Matrix Polynomial almost_complex_lattice_automorphic.L
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)

theorem lt_def_2 {n : ℕ} (U : nat_le_mul_class n) : ∃ M : sq_matrix n ℚ, ∀ z, z ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie U : Set (vec_2 n ℝ))) ↔ le_pow_base_bound M *ᵥ z = 0 := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨M, h⟩ : ∃ M : sq_matrix n ℚ, ∀ x, x ∈ U ↔ M *ᵥ x = 0 := ⟨LinearMap.toMatrix' (.id - U.subtype ∘ₗ f), fun x => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
    exact ⟨fun m => (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, m⟩)).symm, fun m => Set.mem_of_eq_of_mem m (f x).2⟩⟩
  refine ⟨M, fun z => ⟨fun m => (Submodule.span_le (p := LinearMap.ker (le_pow_base_bound M).mulVecLin)).2 ?_ m, fun m => Submodule.span_mono ?_
    (span_rational_characterization.2 fun φ => (h _).2 (funext fun i => by
      simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun m i)))⟩⟩
  · rintro _ ⟨y, m, rfl⟩
    exact funext fun i => by simpa [mulVec, dotProduct, unit_conjugate, map_to_real_x] using congrArg Complex.ofReal (congrFun ((real_span_le_iff
      (W := LinearMap.ker (map_to_real_x M).mulVecLin)).2 (fun x a => (coe_matrix_vecMul_commute M x).trans ((congrArg int_to_rat_coe ((h x).1 a)).trans
        (funext fun _ => Rat.cast_zero))) m) i)
  rintro _ ⟨x, m, rfl⟩
  exact ⟨_, coe_mem_real_span m, funext fun i => Complex.ofReal_ratCast _⟩
open MvPolynomial in
theorem integral_dependence_via_adjoin : property_implies_conclusion := fun S ht D y k hk l v => by
  have := Fact.mk v.hp.1
  obtain ⟨φ₀, j₀, h₀⟩ := tower_one_lower_bound (ι := Fin D.n × Fin D.n) v.ν (fun n => v.le_add_dup.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg) (expressible_by_small_shifted_circuit.units_map_uniformizer v)
  obtain ⟨σ, s⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main (Subfield.closure (Set.range fun i : Bool × _ × _ => cond i.1 (D.filter_add_step y) (D.pm y) i.2.1 i.2.2))
    (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.finite_range _).countable.le_aleph0
      le_rfl)))).1 (φ₀.comp (Subfield.subtype _))
  obtain ⟨φ, e⟩ : ∃ φ, σ.symm.toRingHom.comp φ₀ = φ := ⟨_, rfl⟩
  have f : ∀ b, (cond b (D.filter_add_step y) (D.pm y)).map φ = cond b (D.filter_add_step y) (D.pm y) := fun b => Matrix.ext fun p q =>
    e ▸ σ.symm_apply_eq.2 (s ⟨_, Subfield.subset_closure ⟨(b, p, q), rfl⟩⟩).symm
  obtain ⟨n, Z, _, z, rfl, h⟩ := ht D y k hk l (σ.symm.toRingHom.comp j₀)
  obtain ⟨ψ, e1⟩ : ∃ ψ, eval₂Hom φ (Sum.elim (fun i : Fin n × Fin D.n => Z i.1 i.2) fun i : Fin D.n × Fin D.n =>
    (List.ofFn fun i => D.e2 (Z i)).prod⁻¹ i.1 i.2) = ψ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := ring_hom_common_zero ψ
  have hm : ∀ {M N : sq_matrix D.n _}, ψ.mapMatrix M = ψ.mapMatrix N →
      (MvPolynomial.eval x).mapMatrix M = (MvPolynomial.eval x).mapMatrix N := fun e => Matrix.ext fun p q => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (hx _ ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ e p q)))))
  have a : ∀ (ψ : MvPolynomial (Fin n × Fin D.n ⊕ Fin D.n × Fin D.n) ℂ →+* ℂ) w, ψ.mapMatrix (ad D.L _ w) = ad D.L ℂ (ψ ∘ w) :=
    fun ψ w => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  obtain ⟨g, b⟩ : ∃ g, ∀ ψ : MvPolynomial (Fin n × Fin D.n ⊕ Fin D.n × Fin D.n) ℂ →+* ℂ, ψ.mapMatrix g =
      (List.ofFn fun i => D.e2 fun p => ψ (.X (.inl (i, p)))).prod :=
    ⟨(List.ofFn fun i => 1 + ad D.L _ (fun p => .X (.inl (i, p))) + (2⁻¹ : ℚ) • ad D.L _ (fun p => .X (.inl (i, p))) ^ 2).prod, fun ψ => by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg (List.ofFn · |>.prod) (funext fun i => by
        rw [Function.comp, map_add, map_add, map_one, map_rat_smul, map_pow, a, ← Rat.cast_smul_eq_qsmul ℂ]; norm_num [data_bundle_almost_complex_lattice_automorphic.e2]; rfl)⟩
  let g' : sq_matrix D.n (MvPolynomial (Fin n × Fin D.n ⊕ Fin D.n × Fin D.n) ℂ) := of fun p q => .X (.inr (p, q))
  have c : ∀ ψ : MvPolynomial _ ℂ →+* ℂ, ψ.mapMatrix (g * g') = ψ.mapMatrix 1 → ∀ (M : sq_matrix D.n ℂ) (A : sq_matrix D.n ℚ)
      (Q : p_adic_galois_framework.hermitian_complex_structure D.n ℂ), ψ (Q.aeval fun i : _ × _ => (g * M.map MvPolynomial.C * g' *
        (le_pow_base_bound A).map MvPolynomial.C : sq_matrix D.n _) i.1 i.2) = e_map_i_idempotent (Q.map (ψ.comp MvPolynomial.C)) (ψ.mapMatrix g * M.map (ψ.comp MvPolynomial.C) *
          (ψ.mapMatrix g)⁻¹ * le_pow_base_bound A) := fun ψ u M A Q => by
    rw [map_mul, map_one] at u
    have k : ∀ M : sq_matrix D.n ℂ, M.map (ψ.comp MvPolynomial.C) = ψ.mapMatrix (M.map MvPolynomial.C) := fun _ => rfl
    rw [inv_eq_right_inv u, e_map_i_idempotent, MvPolynomial.eval_map, MvPolynomial.map_aeval, coe_eval₂Hom, MvPolynomial.algebraMap_eq, k,
      ← map_mul, ← map_mul]
    congr 1
    exact funext fun i => congrFun₂ ((map_mul ψ.mapMatrix _ _).trans (congrArg _ ((k _).symm.trans
      (Matrix.ext fun _ _ => map_ratCast (ψ.comp MvPolynomial.C) _)))) i.1 i.2
  have x1 : ∀ i, (fun p => ψ (.X (.inl (i, p)))) = Z i := fun i => funext fun p => by rw [← e1, eval₂Hom_X', Sum.elim_inl]
  have c0_prime_bound : ψ.comp MvPolynomial.C = φ := e1 ▸ eval₂Hom_comp_C _ _
  have bound_iterated := b ψ
  simp only [x1] at bound_iterated
  have u : ψ.mapMatrix (g * g') = ψ.mapMatrix 1 := by
    rw [map_mul, map_one, bound_iterated]
    exact (congrArg _ (Matrix.ext fun p q => show ψ (.X _) = _ by rw [← e1, eval₂Hom_X', Sum.elim_inr])).trans (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
      (List.prod_isUnit (List.forall_mem_ofFn_iff.2 fun i => .of_mul_eq_one _ (e2_product_nilpotent (z i).2)))))
  obtain ⟨M, hM⟩ := lt_def_2 (D.minimal_sub_object y)
  refine ⟨n, _, _, fun i => ⟨(hM _).2 (funext fun p => ?_), ?_⟩, b (MvPolynomial.eval x), fun A Q o t w w_is_grade_zero => ?_⟩
  · simpa [mulVec, dotProduct, map_rat_smul, Rat.smul_def] using hx (∑ q, M p q • .X (.inl (i, q))) (by
      simpa [mulVec, dotProduct, ← x1, map_rat_smul, Rat.smul_def] using congrFun ((hM _).1 (z i).1) p)
  · have := hm (M := ad D.L _ (fun p => .X (.inl (i, p))) ^ 3) (N := 0) (by
      simpa only [map_pow, a, map_zero, Function.comp_def, x1] using (z i).2)
    rwa [map_pow, a, map_zero] at this
  have q : ∀ (χ : ℂ →+* ℂ) (g : sq_matrix D.n ℂ), (Q.aeval fun i : _ × _ => ∑ r, .X (i.1, r) * .C (A r i.2 : ℂ) : p_adic_galois_framework.hermitian_complex_structure D.n ℂ).eval₂ χ
      (fun i => g i.1 i.2) = Q.eval₂ χ fun i => (g * le_pow_base_bound A) i.1 i.2 := fun χ g => by
    rw [← coe_eval₂Hom, MvPolynomial.map_aeval, coe_eval₂Hom, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    exact funext fun i => by simp [Matrix.mul_apply]
  have := (c _ (hm u) _ A Q).symm.trans (hx _ ((c ψ u (1 + (w - 1) • D.filter_add_step y + (w⁻¹ - 1) • D.pm y) A Q).trans (by
    rw [bound_iterated, c0_prime_bound, show Matrix.map _ φ = 1 + (φ w - 1) • D.filter_add_step y + ((φ w)⁻¹ - 1) • D.pm y from Matrix.ext fun p q => by
      simp [one_apply, show φ (D.filter_add_step y p q) = _ from congrFun₂ (f true) p q, show φ (D.pm y p q) = _ from congrFun₂ (f false) p q]]
    refine h A _ o (fun τ r m ⟨u, p, k⟩ => (MvPolynomial.eval_map _ _ _).trans ((q _ _).symm.trans ?_)) _ ((map_ne_zero φ).2 w_is_grade_zero)
    have := congrArg σ.symm.toRingHom (h₀ _ (fun i => r i.1 i.2) (fun s i => u (l ^ s) i.1 i.2) (fun s i => k s i.1 i.2)
      ((t τ u m p).congr fun s => congrArg v.ν (.symm ((q (.id ℂ) ((u (l ^ s)).map Int.cast)).trans (congrArg (Q.eval₂ _)
        (funext fun i => by simp [Matrix.mul_apply, frobenius_lift_framework.map_int_to_rat]))))))
    rw [eval₂_comp_left, e, map_zero] at this
    exact this)))
  rwa [show (MvPolynomial.eval x).comp MvPolynomial.C = .id ℂ from RingHom.ext MvPolynomial.eval_C, MvPolynomial.map_id] at this

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
