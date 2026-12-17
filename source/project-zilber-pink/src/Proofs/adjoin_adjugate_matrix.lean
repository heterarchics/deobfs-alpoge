import Proofs.analytic_convergence_rigidity
import Proofs.adjoint_trace_form
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.adjoin_generator_algebraic_structure
open Matrix Filter Topology almost_complex_lattice_automorphic.L Polynomial

theorem adjoin_element_in_span_of_bounded_products {F A ι : Type} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A] (f : ι → A) (T : Set ι) {a : A}
    (h : a ∈ Algebra.adjoin F (f '' T)) : a ∈ Submodule.span F
      {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ Module.finrank F A ∧ b = (w.map f).prod} := by
  let W := fun m => Submodule.span F {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ m ∧ b = (w.map f).prod}
  have monomial_to_poly : ∀ m, W m ≤ W (m + 1) := fun m => Submodule.span_mono fun _ ⟨w, a, b, c⟩ => ⟨w, a, b.trans m.le_succ, c⟩
  have st : ∀ m, ∀ x ∈ T, ∀ b ∈ W m, f x * b ∈ W (m + 1) := fun m x hx =>
    (Submodule.span_le (p := (W (m + 1)).comap (LinearMap.mulLeft F (f x)))).2 fun _ ⟨w, a, b, c⟩ =>
      Submodule.subset_span ⟨x :: w, List.forall_mem_cons.2 ⟨hx, a⟩, Nat.succ_le_succ b, by rw [c]; simp⟩
  have o : ∀ m, 1 ∈ W m := fun m => Submodule.subset_span ⟨[], by simp, m.zero_le, rfl⟩
  have all : ∀ m, W (m + 1) ≤ W m → ∀ w : List ι, (∀ x ∈ w, x ∈ T) → (w.map f).prod ∈ W m := fun m s w => by
    induction w with
    | nil => exact fun _ => o m
    | cons x w ih => exact fun a => s (st m x (a x List.mem_cons_self) _ (ih fun y hy => a y (List.mem_cons_of_mem _ hy)))
  have P : ∀ m, W (m + 1) ≤ W m ∨ m < Module.finrank F (W (m + 1)) := fun m => by
    induction m with
    | zero => exact (em _).imp_right fun n => (Nat.zero_le _).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (monomial_to_poly 0) n))
    | succ m ih =>
      rcases ih with s | s
      · exact .inl (Submodule.span_le.2 fun _ ⟨w, a, _, c⟩ => c ▸ monomial_to_poly m (all m s w a))
      · exact (em _).imp_right fun n => (Nat.succ_le_of_lt s).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (monomial_to_poly _) n))
  have s := (P _).resolve_right (Submodule.finrank_le _).not_gt
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h
  refine Submodule.span_le.2 (fun b hb => ?_) h
  induction hb using Submonoid.closure_induction_left with
  | one => exact o _
  | mul_left _ hx _ _ ih => obtain ⟨x, hx, rfl⟩ := hx; exact s (st _ x hx _ ih)

variable {D : data_bundle_almost_complex_lattice_automorphic} {R S : Type} [CommRing R] [CommRing S]
theorem map_ad_map (f : R →+* S) (x : vec_2 D.n R) : f.mapMatrix (ad D.L R x) = ad D.L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem ring_hom_map_matVec_mul {n : ℕ} (f : R →+* S) (A : sq_matrix n R) (x : vec_2 n R) : f.mapMatrix A *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) :=
  funext fun i => (f.map_mulVec A x i).symm
theorem pi_single_map_eq_comp {n : ℕ} (f : R →+* S) (i : Fin n) : f ∘ (Pi.single i 1 : vec_2 n R) = Pi.single i 1 :=
  funext fun k => by by_cases e : k = i <;> simp [e]
theorem top {n : ℕ} (W : Submodule S (vec_2 n S)) (f : R →+* S) (h : ∀ x, f ∘ x ∈ W) (x : vec_2 n S) : x ∈ W := by
  rw [pi_eq_sum_univ' x]
  exact sum_mem fun i _ => W.smul_mem _ (pi_single_map_eq_comp f i ▸ h _)
theorem ad_is_injective [Algebra ℚ R] : Function.Injective (ad D.L R) := (injective_iff_map_eq_zero (ad_linear_map_simultaneous_diagonalization_lie D.L R)).2 fun x e => by
  have u : IsUnit (transpose_relation D.L R) := by
    rw [show transpose_relation D.L R = (algebraMap ℚ R).mapMatrix (transpose_relation D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm]
    exact ((isUnit_iff_isUnit_det _).2 (M_nonsingular D.mem).isUnit).map _
  obtain ⟨v, boolean_component_weight⟩ := u.exists_left_inv
  rw [← one_mulVec x, ← boolean_component_weight, ← mulVec_mulVec, show transpose_relation D.L R *ᵥ x = 0 from funext fun i => by
    rw [← single_one_dotProduct i (_ *ᵥ x), ad_trace_bilinear_form, show ad D.L R x = 0 from e, mul_zero, trace_zero]; rfl, mulVec_zero]
variable (D R) in
abbrev analytic_matrix_symplectic : Subalgebra R (sq_matrix D.n R) := Algebra.adjoin R (Set.range (ad D.L R))
theorem ad_mem_adjoin_range_ad (x : vec_2 D.n R) : ad D.L R x ∈ analytic_matrix_symplectic D R := Algebra.subset_adjoin ⟨x, rfl⟩
abbrev map_int_poly_to_rat (R : Type) [CommRing R] [Algebra ℚ R] {n : ℕ} : sq_matrix n ℚ →ₐ[ℚ] sq_matrix n R := (Algebra.ofId ℚ R).mapMatrix
theorem matrix_map_commutes_with_ad [Algebra ℚ R] (x : vec_2 D.n ℚ) : map_int_poly_to_rat R (ad D.L ℚ x) = ad D.L R (algebraMap ℚ R ∘ x) := map_ad_map (algebraMap ℚ R) x
theorem adjoin_closure_under_map [Algebra ℚ R] {T : Set (sq_matrix D.n ℚ)} (B : Subalgebra R (sq_matrix D.n R)) (h : ∀ a ∈ T, map_int_poly_to_rat R a ∈ B) {a}
    (ha : a ∈ Algebra.adjoin ℚ T) : map_int_poly_to_rat R a ∈ B := Algebra.adjoin_le (S := (B.restrictScalars ℚ).comap (map_int_poly_to_rat R)) h ha
structure is_idempotent_adjoint_compatible (p : sq_matrix D.n R) : Prop where
  id : p * p = p
  l : ∀ x, p * ad D.L R x = ad D.L R (p *ᵥ x)
  r : ∀ x, ad D.L R x * p = ad D.L R (p *ᵥ x)
variable {p : sq_matrix D.n R}
theorem is_idempotent_adjoint_compatible.map (h : is_idempotent_adjoint_compatible p) (f : R →+* S) : is_idempotent_adjoint_compatible (f.mapMatrix p) := ⟨by rw [← map_mul, h.id],
  top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L S) (ad_linear_map_simultaneous_diagonalization_lie D.L S ∘ₗ mulVecLin _)) f fun x => by
    show f.mapMatrix p * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [ring_hom_map_matVec_mul, ← map_ad_map, ← map_ad_map, ← map_mul, h.l],
  top (LinearMap.eqLocus (LinearMap.mulRight S _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L S) (ad_linear_map_simultaneous_diagonalization_lie D.L S ∘ₗ mulVecLin _)) f fun x => by
    show ad D.L S (f ∘ x) * f.mapMatrix p = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [ring_hom_map_matVec_mul, ← map_ad_map, ← map_ad_map, ← map_mul, h.r]⟩
theorem is_idempotent_adjoint_compatible.mapped_G_satisfies_condition (h : is_idempotent_adjoint_compatible p) {c} (hc : c ∈ analytic_matrix_symplectic D R) : p * c = c * p :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hc (by rintro _ ⟨x, rfl⟩; exact (h.l x).trans (h.r x).symm)
theorem is_idempotent_adjoint_compatible.mul (h : is_idempotent_adjoint_compatible p) {c} (hc : c ∈ analytic_matrix_symplectic D R) (d) : p * (c * d) = p * c * (p * d) := by
  rw [← mul_assoc (p * c), mul_assoc p c p, ← h.mapped_G_satisfies_condition hc, ← mul_assoc p p, h.id, mul_assoc]
theorem is_idempotent_adjoint_compatible.commutator_x (h : is_idempotent_adjoint_compatible p) (x y) : p *ᵥ ad D.L R x *ᵥ y = ad D.L R (p *ᵥ x) *ᵥ p *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, h.r, mulVec_mulVec, h.id, h.l]
theorem is_idempotent_adjoint_compatible.lift_equiv (h : is_idempotent_adjoint_compatible p) (W : Submodule R (sq_matrix D.n R)) (h1 : p ∈ W) (h2 : ∀ x, p * ad D.L R x ∈ W)
    (h3 : ∀ c ∈ analytic_matrix_symplectic D R, ∀ d ∈ analytic_matrix_symplectic D R, p * c ∈ W → p * d ∈ W → p * c * (p * d) ∈ W) {c} (hc : c ∈ analytic_matrix_symplectic D R) : p * c ∈ W := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact h2 x
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact W.smul_mem _ h1
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | mul x y a b hx hy => rw [h.mul a]; exact h3 x a y b hx hy

theorem gamma_in_level3_implies_L_property [Algebra ℚ R] (h : is_idempotent_adjoint_compatible p) (ψ : sq_matrix D.n R ≃ₗ[R] sq_matrix D.n R) (h1 : ψ p = p)
    (h2 : ∀ c ∈ analytic_matrix_symplectic D R, ∀ d ∈ analytic_matrix_symplectic D R, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d))
    (h3 : ∀ x, ∃ x', ψ (ad D.L R (p *ᵥ x)) = ad D.L R (p *ᵥ x')) :
    ∃ u, N.is_good_transform D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ c ∈ analytic_matrix_symplectic D R, ψ (p * c) * u = u * (p * c) := by
  choose v boolean_component_weight using h3
  obtain ⟨m, hm⟩ : ∃ m : sq_matrix D.n R, ∀ i, m *ᵥ Pi.single i 1 = v (Pi.single i 1) :=
    ⟨(of fun i => v (Pi.single i 1))ᵀ, fun i => mulVec_single_one _ i⟩
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ : ∃ w : sq_matrix D.n R, p * w = w ∧ ∀ x, ψ (ad D.L R (p *ᵥ x)) = ad D.L R (w *ᵥ x) :=
    ⟨p * m, by rw [← mul_assoc, h.id], fun x => by
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, map_sum, map_smul, boolean_component_weight, ← mulVec_mulVec, hm]⟩
  have W_cubed_zero : w * p = w := mulVec_injective (funext fun x => ad_is_injective (by
    rw [← mulVec_mulVec, ← w_of_WEx_identity, ← w_of_WEx_identity, mulVec_mulVec, h.id]))
  have W_Ex_zero_if_EE_eigen : ∀ x, w * ad D.L R x = ad D.L R (w *ᵥ x) * w := fun x => mulVec_injective (funext fun y => ad_is_injective (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetry_lie_algebra_adjoint_properties, ← w_of_WEx_identity, ← w_of_WEx_identity, ← w_of_WEx_identity, h.commutator_x, ad_antisymmetry_lie_algebra_adjoint_properties, map_sub, ← h.l, ← h.l,
      h2 _ (ad_mem_adjoin_range_ad x) _ (ad_mem_adjoin_range_ad y), h2 _ (ad_mem_adjoin_range_ad y) _ (ad_mem_adjoin_range_ad x)]))
  have u1 : (w + (1 - p)) * p = w := by rw [add_mul, sub_mul, W_cubed_zero, one_mul, h.id, sub_self, add_zero]
  have double_submodule_via_product : p * (w + (1 - p)) = w := by rw [mul_add, mul_sub, w_of_EE_identity, mul_one, h.id, sub_self, add_zero]
  have triple_product_of_t_minus_one_is_zero : (w + (1 - p)) * (1 - p) = 1 - p := by rw [mul_sub, u1, mul_one, add_sub_cancel_left]
  have h_val_eq_max : ∀ x, ad D.L R (w *ᵥ x) * (w + (1 - p)) = w * ad D.L R x := fun x => by
    rw [W_Ex_zero_if_EE_eigen, ← w_of_EE_identity, ← mulVec_mulVec, ← h.r, w_of_EE_identity, mul_assoc, double_submodule_via_product, mul_assoc, w_of_EE_identity]
  refine ⟨w + (1 - p), ⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun x => ?_), fun x => ?_⟩,
    u1.trans double_submodule_via_product.symm, triple_product_of_t_minus_one_is_zero, fun c hc => ?_⟩
  · let W := LinearMap.range (ad_linear_map_simultaneous_diagonalization_lie D.L R ∘ₗ mulVecLin p)
    have a : W ≤ W.comap ψ.toLinearMap := by rintro _ ⟨x, rfl⟩; exact ⟨_, (boolean_component_weight x).symm⟩
    have b := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W _ a) fun z => by
      obtain ⟨z, rfl⟩ := W.mkQ_surjective z
      exact ⟨W.mkQ (ψ.symm z), congrArg W.mkQ (ψ.apply_symm_apply z)⟩
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero W).1 ((injective_iff_map_eq_zero _).1 b
      (W.mkQ (ψ.symm (ad D.L R (p *ᵥ x)))) ((Submodule.Quotient.mk_eq_zero W).2 ⟨x, (ψ.apply_symm_apply _).symm⟩))
    have c := ad_is_injective ((w_of_WEx_identity z).symm.trans (ψ.eq_symm_apply.1 hz))
    exact ⟨p *ᵥ z + (1 - p) *ᵥ x, by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, u1, triple_product_of_t_minus_one_is_zero, c, sub_mulVec, one_mulVec, add_sub_cancel]⟩
  · rw [add_mulVec, ad_additive_adjoint_structure_constants, add_mul (ad _ _ _), h_val_eq_max, add_mul, sub_mulVec, one_mulVec, ad_subtractive_simultaneous_diagonalization_lie, ← h.r, ← mul_one_sub, mul_assoc,
      one_sub_mul p (w + _), double_submodule_via_product, add_sub_cancel_left, mul_one_sub, one_sub_mul, h.l, h.r]
  · refine h.lift_equiv (LinearMap.eqLocus (LinearMap.mulRight R _ ∘ₗ ψ.toLinearMap) (LinearMap.mulLeft R _)) ?_ (fun x => ?_)
      (fun c a d b e f => ?_) hc
    · show ψ p * _ = _ * p
      rw [h1, u1, double_submodule_via_product]
    · show ψ _ * _ = _ * (p * _)
      rw [← mul_assoc, u1, h.l, w_of_WEx_identity, h_val_eq_max]
    · have e : ψ _ * _ = _ * _ := e
      have f : ψ _ * _ = _ * _ := f
      show ψ _ * _ = _ * _
      rw [h2 c a d b, mul_assoc, f, ← mul_assoc, e, mul_assoc]

theorem gen (el : group_action_closure_axioms) [Algebra ℚ R] {U c S O} (t : D.stewart_theorem_identity U D.y₀) (s : D.shifted_set U D.y₀ = D.X) (hc : c ∈ D.X) (hS : S ∈ 𝓝[D.X] c)
    (hO : O ∈ 𝓝 (1 : sq_matrix D.n ℝ)) (W : Submodule R (vec_2 D.n R)) (b : ∀ x ∈ W, ∀ y ∈ W, ad D.L R x *ᵥ y ∈ W)
    (h : ∀ α, ∀ y ∈ S, ∀ x, bounded_by_iterated D α y x → map_to_real_x α ∈ O → algebraMap ℚ R ∘ x ∈ W) : ∀ x ∈ U, algebraMap ℚ R ∘ x ∈ W :=
  ((el D).2.2.2.2 U t s c hc).2 S hS ((W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ R).compLeft _))
    (fun x hx y hy => by
      have := b _ hx _ hy
      rwa [show ((Algebra.linearMap ℚ R).compLeft _) x = algebraMap ℚ R ∘ x from rfl, ← map_ad_map,
        show ((Algebra.linearMap ℚ R).compLeft _) y = algebraMap ℚ R ∘ y from rfl, ring_hom_map_matVec_mul] at this)
    fun y hy cm x hx => (((el D).1 y cm).2.1 x hx O hO).elim fun α a => h α y hy x a.1 a.2

end almost_complex_lattice_automorphic.galois_descent_framework.adjoin_generator_algebraic_structure
