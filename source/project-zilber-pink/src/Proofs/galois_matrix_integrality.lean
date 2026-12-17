import Proofs.hecke_polynomial_lifting
import Proofs.congruence_mod_p_filtration
import Proofs.frobenius_adic_lifting
import Proofs.adic_lifting_frobenius
import Proofs.complex_embedding_compat
import Proofs.orbit_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition valuation_embedding_lifting
open frobenius_lift_framework (graded_structure)
open algebraic_group_decomposition.differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2)
open LT.A (fixed_weight_structure)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem maximal_ideal_identification (w : loc_global_hypotheses) (e : Loc p) : project_onto_lie_g p e.W = IsLocalRing.maximalIdeal e.W := by
  obtain ⟨-, h, d⟩ := (w.2 p e).1
  exact (congrArg (fun a => Ideal.span {a}) (Subtype.ext e.hϖ.symm)).trans d.symm
theorem prime_power_vanishing (w : loc_global_hypotheses) (e : Loc p) : adic_lift_structure p e.ι := by
  obtain ⟨-, P, -, -, -, -, r, -⟩ := w.2 p e
  have loc : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a u => by
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have t : (a.1.1 : ℂ) * y = 1 := congrArg Subtype.val hy
    exact .of_mul_eq_one ⟨a.1⁻¹, show (a.1.1 : ℂ)⁻¹ ∈ e.w.V from (inv_eq_of_mul_eq_one_right t).symm ▸ y.2⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one t (congrArg Subtype.val z)))
  refine ⟨e.v.hp.1, P.2, fun a => ?_, loc, fun x => (r x).imp fun a h u => ?_, fun a b h =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  · exact Ideal.mem_span_singleton.symm.trans ((SetLike.ext_iff.1 (maximal_ideal_identification w e) a).trans (not_congr ⟨fun u => u.map e.ι, loc a⟩))
  · obtain ⟨y, hy⟩ := u.exists_right_inv
    have := (e.v.ν.map_mul _ _).symm.trans ((congrArg (fun z : e.w.V => e.v.ν z.1) hy).trans e.v.ν.map_one)
    exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.valuation_power_set_bound _).1 y.2)).ne this
theorem trivial_proposition_congruence_adic_lifting (w : loc_global_hypotheses) : local_field_conditions := ⟨fun _ h => (algebraic_number_approximation_bound h).imp fun _ h p e o => h p _ _ _ (prime_power_vanishing w e) o, fun p e o =>
  ⟨fun x k f => frobenius_approximation_congruence_adic_lifting e.v.hp.1 (w.2 p e).2.1.1 (w.2 p e).2.2.2.1 (.id _) (maximal_ideal_identification w e ▸ inferInstance : (project_onto_lie_g p e.W).IsPrime) k x
    (by rw [f, sub_self]; exact dvd_zero _), fun _ _ _ => (prime_power_vanishing w e).approx_sqrt o, (prime_power_vanishing w e).zeta (w.2 p e).2.2.2.1⟩⟩

theorem proportional_entries_from (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {g : sq_matrix n ℂ} (h : ∀ σ : fixed_weight_structure, g.map σ = g) : ∃ θ, le_pow_base_bound θ = g := by
  choose θ t using fun i j => LT.A.galois_fixed_by_valuation_approximation a2 fun σ => congrFun₂ (h σ) i j
  exact ⟨of θ, Matrix.ext t⟩
theorem weight_condition_ring_map {L : structure_alt_jac n} {g : sq_matrix n A} (τ : A →+* B) (i : Function.Injective τ) (h : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (g.map τ)) : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g := fun x => by
  have a : ∀ v, (ad L A v).map τ = ad L B (τ ∘ v) := fun v => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  exact Matrix.map_injective i (show (g * _).map τ = (_ * g).map τ by rw [Matrix.map_mul, Matrix.map_mul, a, a, h, phi_mul_vec_compat])
theorem galois_fixed_matrix_factorization_from_countable_subfield (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) : galois_fixed_matrix_factorization := fun D p v g g' y hy hp hm e fx gy hV => by
  have t : ∀ θ θ' : sq_matrix D.n ℚ, L.parabolic_automorphism_structure D.L (le_pow_base_bound θ) → θ * θ' = 1 → le_pow_base_bound θ *ᵥ unit_conjugate y = unit_conjugate y → D.Hom D θ ∧ transpose_2 θ y = y := fun θ θ' a b c => by
    have q : (θ.map (Rat.castHom ℝ)).map Complex.ofRealHom = le_pow_base_bound θ := Matrix.ext fun _ _ => Complex.ofReal_ratCast _
    have f : transpose_2 θ y = y := funext fun i => Complex.ofReal_injective
      (congrFun ((L.mat_vec_mul_commutes_real_embedding _ y).trans ((congrArg (· *ᵥ unit_conjugate y) q).trans c)) i)
    exact ⟨⟨weight_condition_ring_map (Rat.castHom ℂ) Rat.cast_injective a, fun x hx => R.group_action_preserves_orbit_forward (g' := θ'.map (Rat.castHom ℝ))
      (weight_condition_ring_map Complex.ofRealHom Complex.ofReal_injective (q ▸ a)) ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by
        rw [b]; exact Matrix.map_one _ (map_zero _) (map_one _))) (connectedComponentIn_subset _ _ hy) (Set.mem_of_eq_of_mem f hy)
      ((connectedComponentIn_eq hy).le hx)⟩, f⟩
  obtain ⟨θ', rfl⟩ := proportional_entries_from a2 (g := g') fun σ => right_inv_eq_right_inv (A := g) (by
    rw [← fx σ, ← Matrix.map_mul, e]; exact Matrix.map_one _ (map_zero σ) (map_one σ)) e
  obtain ⟨θ, rfl⟩ := proportional_entries_from a2 fx
  have e' : θ * θ' = 1 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((Matrix.map_mul (f := Rat.castHom ℂ)).trans
    (e.trans (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have c : (∏ s : Fin D.n × Fin D.n, (θ s.1 s.2).den * (θ' s.2 s.1).den).Coprime p :=
    .prod_left fun s _ => (p_adic_unit_denominator_coprime hp v.lt (hV _ _).1).mul_left (p_adic_unit_denominator_coprime hp v.lt (hV _ _).2)
  have bounded_of_succ : ∀ (q : ℚ) (d : ℕ), q.den ∣ d → (d * q).den = 1 := fun q d ⟨r, h⟩ => by
    rw [show d * q = (r * q.num : ℤ) by rw [h]; push_cast; rw [← q.mul_den_eq_num]; ring, Rat.den_intCast]
  have dvd_map := fun i j => Finset.dvd_prod_of_mem (fun s : Fin D.n × Fin D.n => (θ s.1 s.2).den * (θ' s.2 s.1).den)
    (Finset.mem_univ (i, j))
  exact ⟨θ, rfl, ⟨_, c, Finset.prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), (t θ θ' hm e' gy).1, θ',
    (t θ' θ (hm.action_preserves_membership e) (mul_eq_one_comm.1 e') (by rw [← gy, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, gy])).1,
    mul_eq_one_comm.1 e', e', fun i j => ⟨bounded_of_succ _ _ (dvd_of_mul_right_dvd (dvd_map i j)), bounded_of_succ _ _ (dvd_of_mul_left_dvd (dvd_map i j))⟩⟩, (t θ θ' hm e' gy).2⟩

theorem conjugate_fixed_by_galois {P d : sq_matrix n A} (u : IsUnit P.det) (τ : A →+* A) (h : P⁻¹ * P.map τ * d.map τ = d * (P⁻¹ * P.map τ)) :
    (P * d * P⁻¹).map τ = P * d * P⁻¹ := by
  rw [Matrix.map_mul, Matrix.map_mul, inv_map_ring_hom u, ← mul_nonsing_inv_cancel_left P (P.map τ * _) u, ← mul_assoc P⁻¹, h,
    ← mul_assoc, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (τ.map_det P ▸ u.map τ)]
theorem galois_fixed_matrix_vector_product {τ : A →+* A} {P : sq_matrix n A} {x : vec_2 n A} (h : P.map τ = P) (h' : ∀ i, τ (x i) = x i) (i) : τ ((P *ᵥ x) i) = (P *ᵥ x) i :=
  (congrFun (phi_mul_vec_compat τ P x) i).symm.trans (by rw [h, show τ ∘ x = x from funext h'])
def option_eval_selector (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem local_embedding_injective (e : Loc p) : Function.Injective (option_eval_selector e) := fun _ _ h => Subtype.ext (Subtype.ext h)
theorem norm_bound_via_real_span (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (option_degree_weight : local_field_conditions) : heat_kernel_expansion := fun D C g _ => by
  classical
  obtain ⟨-, u, al, -⟩ := g.approximation_main_estimate
  replace u := (isUnit_iff_isUnit_det _).1 u
  choose c hc using fun s : Fin D.n × Fin D.n => option_degree_weight.1 _ (al s.1 s.2)
  obtain ⟨c₀, h₀⟩ := option_degree_weight.1 g.P₀.det⁻¹ (mem_algebraicClosure_iff.1 (inv_mem (by
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => mem_algebraicClosure_iff.2 (al _ _)))))
  refine ⟨∑ s, c s + c₀ + 2, by omega, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : sq_matrix D.n e.W, P.map (option_eval_selector e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (local_embedding_injective _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (inv_map_ring_hom v (option_eval_selector e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.sigma_on_W = P := Matrix.ext fun i j => local_embedding_injective _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k left_kernel_of_one_minus_eps hx => ?_⟩
  choose z hz using fun i => (option_degree_weight.2 p e.toLoc (by omega)).1 _ k (galois_fixed_matrix_vector_product f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := proportional_entries_from a2 (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => conjugate_fixed_by_galois u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact inner_product_identity.2 fun i j h => by simp [left_kernel_of_one_minus_eps σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show unit_conjugate (int_to_rat_coe (θ *ᵥ fun i => z i)) = le_pow_base_bound θ *ᵥ fun i => z i from funext fun i => by simp [unit_conjugate, int_to_rat_coe, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = option_eval_selector e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, phi_mul_vec_compat]
    by_cases h : i ∈ J <;> simp [h, option_eval_selector]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨galois_fixed_matrix_vector_product ((inv_map_ring_hom v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]

end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
