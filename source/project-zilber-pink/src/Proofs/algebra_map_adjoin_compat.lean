import Proofs.adjoin_adjugate_matrix
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.adjoin_generator_algebraic_structure
open Matrix Filter Topology almost_complex_lattice_automorphic.L Polynomial
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {F K : Type} [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] {π : sq_matrix D.n F}
  {α : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {x : vec_2 D.n ℚ}

theorem scale_integer_matrix (q : ℚ) : algebraMap F K (algebraMap ℚ F q) = algebraMap ℚ K q :=
  DFunLike.congr_fun (Subsingleton.elim ((algebraMap F K).comp (algebraMap ℚ F)) (algebraMap ℚ K)) q
theorem map_matrix_algebra_compat (a : sq_matrix D.n ℚ) : (algebraMap F K).mapMatrix (map_int_poly_to_rat F a) = map_int_poly_to_rat K a := Matrix.ext fun _ _ => scale_integer_matrix _
theorem height_range_card (h : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (vec_2 D.n ℚ)))) (W : Submodule K (vec_2 D.n K))
    (hW : ∀ x ∈ U, algebraMap ℚ K ∘ x ∈ W) : ∀ x, (algebraMap F K).mapMatrix π *ᵥ x ∈ W :=
  top (W.comap (mulVecLin _)) (algebraMap F K) fun x => by
    show (algebraMap F K).mapMatrix π *ᵥ (algebraMap F K ∘ x) ∈ W
    rw [ring_hom_map_matVec_mul]
    refine Submodule.span_le (p := (W.restrictScalars F).comap ((Algebra.linearMap F K).compLeft _)) |>.2 ?_ (h x)
    rintro _ ⟨z, hz, rfl⟩
    show algebraMap F K ∘ algebraMap ℚ F ∘ z ∈ W
    rw [show algebraMap F K ∘ algebraMap ℚ F ∘ z = algebraMap ℚ K ∘ z from funext fun _ => scale_integer_matrix _]
    exact hW z hz
theorem exp_scaled_by_y_in_closure (h : bounded_by_iterated D α y x) : ∃ P : ℚ[X], α = aeval (ad D.L ℚ x) P := by
  have := h.2.2.2.2.le (Algebra.self_mem_adjoin_singleton ℚ α)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem zero_zero_from_blocks (h : bounded_by_iterated D α y x) : ∃ P : ℚ[X], ad D.L ℚ x = aeval α P := by
  have := h.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem measure_ae_in_interval {c} (h : c ∈ analytic_matrix_symplectic D K) (P : ℚ[X]) : aeval c P ∈ analytic_matrix_symplectic D K :=
  Algebra.adjoin_le (S := (analytic_matrix_symplectic D K).restrictScalars ℚ) (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℚ c)
theorem element_in_set_under_condition (h : bounded_by_iterated D α y x) : map_int_poly_to_rat K α ∈ analytic_matrix_symplectic D K := by
  obtain ⟨P, rfl⟩ := exp_scaled_by_y_in_closure h
  rw [← aeval_algHom_apply, matrix_map_commutes_with_ad]
  exact measure_ae_in_interval (ad_mem_adjoin_range_ad _) P
theorem to_mvpolynomial {p c c' : sq_matrix D.n K} (ψ χ : sq_matrix D.n K →ₗ[K] sq_matrix D.n K) (h : ∀ m, ψ (p * c ^ m) = χ (p * c' ^ m)) (P : ℚ[X]) :
    ψ (p * aeval c P) = χ (p * aeval c' P) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial m a => simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, LinearMap.map_smul_of_tower, h]

theorem intertwining_subalgebra_mem_iff (el : group_action_closure_axioms) (left_right_mul : algebra_isomorphism_extension) : idempotent_commutation_property_galois_descent_framework := by
  intro D U F K _ _ _ _ _ π t s h1 h2 c hc S hS O hO p 𝒜 B
  have cF : is_idempotent_adjoint_compatible π := ⟨h1, fun x => (h2 x).1, fun x => (h2 x).2.1⟩
  have large_bound_formula : is_idempotent_adjoint_compatible p := cF.map (algebraMap F K)
  have G : ∀ W : Submodule K (vec_2 D.n K), (∀ x ∈ W, ∀ y ∈ W, ad D.L K x *ᵥ y ∈ W) → (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, bounded_by_iterated D α y x →
      algebraMap ℚ K ∘ x ∈ W) → ∀ x, p *ᵥ x ∈ W := fun W a b => height_range_card (fun x => (h2 x).2.2) W
    (gen el t s hc hS hO W a fun α y hy x e o => b α ⟨⟨y, hy, x, e⟩, o⟩ y hy x e)
  refine ⟨fun z az hz zp => ?_, fun ℰ δ δ' ρ h_triangular mδ nd hρ tr => ?_⟩
  · have root_of_unity_or_theta := (isUnit_iff_isUnit_det _).2 az.1
    have := G (LinearMap.eqLocus (mulVecLin (z * p)) (mulVecLin p)) (fun x a y b => ?_) fun α a y _ x e => ad_is_injective (D := D) ?_
    · refine mulVec_injective (funext fun x => ?_)
      have : (z * p) *ᵥ p *ᵥ x = p *ᵥ p *ᵥ x := this x
      rwa [mulVec_mulVec, mulVec_mulVec, mul_assoc, large_bound_formula.id] at this
    · have a : (z * p) *ᵥ x = p *ᵥ x := a
      have b : (z * p) *ᵥ y = p *ᵥ y := b
      show (z * p) *ᵥ _ = p *ᵥ _
      rw [← mulVec_mulVec] at a b ⊢
      rw [large_bound_formula.commutator_x, parabolic_automorphism_structure.commutator_x az.2, a, b]
    · obtain ⟨P, hP⟩ := zero_zero_from_blocks e
      have m := element_in_set_under_condition (K := K) e
      have := to_mvpolynomial (p := p) (c := map_int_poly_to_rat K α) (c' := map_int_poly_to_rat K α) (LinearMap.mulLeft K z) (LinearMap.mulRight K z) (fun k => by
        show z * _ = _ * z
        induction k with
        | zero => rw [pow_zero, mul_one, zp]
        | succ k ih => rw [pow_succ', large_bound_formula.mul m, ← mul_assoc, show z * (p * map_int_poly_to_rat K α) = p * map_int_poly_to_rat K α * z from hz α a, mul_assoc, ih, ← mul_assoc]) P
      rw [aeval_algHom_apply, ← hP, matrix_map_commutes_with_ad, large_bound_formula.l] at this
      show ad D.L K ((z * p) *ᵥ _) = ad D.L K (p *ᵥ _)
      rw [← mulVec_mulVec]
      exact root_of_unity_or_theta.mul_right_cancel ((az.2 _).symm.trans this)
  rcases Nat.eq_zero_or_pos D.n with n0 | n0
  · haveI : IsEmpty (Fin D.n) := by rw [n0]; infer_instance
    exact ⟨1, ⟨by simp, fun _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  let ι := {w : List (sq_matrix D.n ℚ) // (∀ α ∈ w, α ∈ 𝒜) ∧ w.length ≤ D.n ^ 2}
  have complement_wrt_subalgebra_sup : ∀ w : List (sq_matrix D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → map_int_poly_to_rat F w.prod ∈ analytic_matrix_symplectic D F := fun w a => by
    rw [map_list_prod]
    exact list_prod_mem fun b hb => by
      obtain ⟨α, m, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨y, -, x, e⟩, -⟩ := a α m
      exact element_in_set_under_condition e
  have rc : ∀ α ∈ 𝒜, ∃ c ∈ analytic_matrix_symplectic D K, ρ α = p * c := fun α a => by
    obtain ⟨y, hy, x, e⟩ := a.1
    obtain ⟨x', h⟩ := hρ α a y hy x e
    obtain ⟨P, hP⟩ := exp_scaled_by_y_in_closure e
    exact ⟨_, measure_ae_in_interval (ad_mem_adjoin_range_ad x') P, (h P).1 hP⟩
  have scaled_matrix_entry : ∀ w : List (sq_matrix D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → ∃ c ∈ analytic_matrix_symplectic D K, p * (w.map ρ).prod = p * c := fun w => by
    induction w with
    | nil => exact fun _ => ⟨1, one_mem _, rfl⟩
    | cons α w ih =>
      intro a
      obtain ⟨c, c1, c2⟩ := rc α (a α List.mem_cons_self)
      obtain ⟨d, d1, d2⟩ := ih fun y hy => a y (List.mem_cons_of_mem _ hy)
      exact ⟨c * d, mul_mem c1 d1, by
        rw [List.map_cons, List.prod_cons, c2, ← mul_assoc, ← mul_assoc, large_bound_formula.id, mul_assoc, large_bound_formula.mul c1, d2, ← large_bound_formula.mul c1]⟩
  let a := fun w : List (sq_matrix D.n ℚ) => π * map_int_poly_to_rat F w.prod
  let a' := fun w : List (sq_matrix D.n ℚ) => p * (w.map ρ).prod
  have am : ∀ w v, (∀ α ∈ w, α ∈ 𝒜) → a w * a v = a (w ++ v) ∧ a' w * a' v = a' (w ++ v) := fun w v m =>
    ⟨by simp only [a]; rw [List.prod_append, map_mul, cF.mul (complement_wrt_subalgebra_sup w m)], by
      obtain ⟨c, c1, c2⟩ := scaled_matrix_entry w m
      simp only [a']
      rw [List.map_append, List.prod_append, ← mul_assoc p, c2, ← large_bound_formula.mul c1, mul_assoc]⟩
  have red : ∀ B₁ ≤ analytic_matrix_symplectic D F, (∀ x, ad D.L F (π *ᵥ x) ∈ B₁) → ∀ c ∈ analytic_matrix_symplectic D F, ∃ b ∈ B₁, π * b = π * c := fun B₁ le h c hc =>
    cF.lift_equiv ((Subalgebra.toSubmodule B₁).map (LinearMap.mulLeft F π)) ⟨1, one_mem B₁, mul_one π⟩
      (fun x => ⟨_, h x, by rw [← cF.l]; exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) h1)⟩)
      (fun _ _ _ _ ⟨u, u1, double_submodule_via_product⟩ ⟨v, v1, v2⟩ => ⟨u * v, B₁.mul_mem u1 v1, by rw [← double_submodule_via_product, ← v2]; exact cF.mul (le u1) v⟩) hc
  have sp : ∀ c ∈ analytic_matrix_symplectic D F, π * c ∈ Submodule.span F (Set.range fun w : ι => a w.1) := fun c m => by
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := red (Algebra.adjoin F (map_int_poly_to_rat F '' 𝒜)) (Algebra.adjoin_le (by
      rintro _ ⟨α, ⟨⟨y, -, x, e⟩, -⟩, rfl⟩; exact element_in_set_under_condition e)) (height_range_card (K := F) (fun x => (h2 x).2.2)
        ((Subalgebra.toSubmodule (Algebra.adjoin F (map_int_poly_to_rat F '' 𝒜))).comap (ad_linear_map_simultaneous_diagonalization_lie D.L F)) (gen el t s hc hS hO _ (fun x hx y hy => by
          show ad D.L F _ ∈ Algebra.adjoin F (map_int_poly_to_rat F '' 𝒜)
          rw [ad_antisymmetry_lie_algebra_adjoint_properties]; exact sub_mem (mul_mem hx hy) (mul_mem hy hx)) fun α y hy x e o => by
          show ad D.L F _ ∈ Algebra.adjoin F (map_int_poly_to_rat F '' 𝒜)
          rw [← matrix_map_commutes_with_ad]
          exact adjoin_closure_under_map _ (fun b k => by
            rw [show b = α from k]
            exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (show α ∈ 𝒜 from ⟨⟨y, hy, x, e⟩, o⟩)))
            (e.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)))) c m
    rw [← k_leq_R_bound]
    refine Submodule.span_le (p := (Submodule.span F (Set.range fun w : ι => a w.1)).comap (LinearMap.mulLeft F π)) |>.2 ?_ (adjoin_element_in_span_of_bounded_products _ _ bound_iterated)
    rintro _ ⟨w, w_of_EE_identity, w_of_WEx_identity, rfl⟩
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at w_of_WEx_identity
    exact Submodule.subset_span ⟨⟨w, w_of_EE_identity, w_of_WEx_identity⟩, congrArg (π * ·) (map_list_prod (map_int_poly_to_rat F) w)⟩
  have discriminant_of_z : map_int_poly_to_rat F δ ∈ analytic_matrix_symplectic D F := adjoin_closure_under_map _ (by rintro _ ⟨x, -, rfl⟩; rw [matrix_map_commutes_with_ad]; exact ad_mem_adjoin_range_ad _) mδ
  obtain ⟨⟨η, h_eta_ne_one⟩, choose_property_2⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft F (⟨_, discriminant_of_z⟩ : analytic_matrix_symplectic D F))).1
    (fun u v e => Subtype.ext ((h_triangular.map (map_int_poly_to_rat F)).mul_left_cancel (congrArg Subtype.val e))) 1
  replace choose_property_2 : map_int_poly_to_rat F δ * η = 1 := congrArg Subtype.val choose_property_2
  have theta_functoriality : B ≤ analytic_matrix_symplectic D F := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact ad_mem_adjoin_range_ad _)
  let matrix_from_element_and_half := Submodule.span K (Set.range fun w : ι => (a w.1).map (algebraMap F K))
  have matrix_right_inverse : ∀ c ∈ analytic_matrix_symplectic D F, (algebraMap F K).mapMatrix (π * c) ∈ matrix_from_element_and_half := fun c m =>
    Submodule.span_le (p := (matrix_from_element_and_half.restrictScalars F).comap (Algebra.ofId F K).mapMatrix.toLinearMap) |>.2
      (by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span (R := K) ⟨w, rfl⟩) (sp c m)
  have matrix_left_inverse : matrix_from_element_and_half * matrix_from_element_and_half ≤ matrix_from_element_and_half := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    have := matrix_right_inverse _ (mul_mem (complement_wrt_subalgebra_sup w.1 w.2.1) (complement_wrt_subalgebra_sup v.1 v.2.1))
    rwa [cF.mul (complement_wrt_subalgebra_sup w.1 w.2.1), map_mul] at this
  have unit_shift_lemma : ∀ c ∈ analytic_matrix_symplectic D K, p * c ∈ matrix_from_element_and_half := fun c m => large_bound_formula.lift_equiv matrix_from_element_and_half (by simpa using matrix_right_inverse 1 (one_mem _))
    (top (matrix_from_element_and_half.comap (LinearMap.mulLeft K p ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L K)) (algebraMap F K) fun x => by
      have := matrix_right_inverse _ (ad_mem_adjoin_range_ad x)
      rwa [map_mul, map_ad_map] at this) (fun _ _ _ _ u v => matrix_left_inverse (Submodule.mul_mem_mul u v)) m
  have group_action_jet_inverse_transfer : ∀ ε ∈ ℰ, ∀ w : List (sq_matrix D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 →
      (ε.map (algebraMap F K) * δ' * a' w).trace = algebraMap F K (ε * map_int_poly_to_rat F δ * a w).trace := fun ε m w u v => by
    have := tr ε m w u v
    rwa [show (δ * w.prod).map (algebraMap ℚ F) = map_int_poly_to_rat F δ * map_int_poly_to_rat F w.prod from map_mul (map_int_poly_to_rat F) _ _, mul_assoc _ p, ← mul_assoc (ε * π),
      mul_assoc ε π, cF.mapped_G_satisfies_condition discriminant_of_z, ← mul_assoc ε, mul_assoc _ π] at this
  obtain ⟨ψ, combined_map_normalized_theta_component, psi_natAdd_succ_eq⟩ := left_right_mul F K ι (ℰ × ι) D.n (fun w => a w.1) (fun w => a' w.1) (fun m => m.1.1 * map_int_poly_to_rat F δ * a m.2.1)
    (fun m => m.1.1.map (algebraMap F K) * δ' * a' m.2.1)
    (fun w v => by rw [← cF.mul (complement_wrt_subalgebra_sup w.1 w.2.1)]; exact sp _ (mul_mem (complement_wrt_subalgebra_sup w.1 w.2.1) (complement_wrt_subalgebra_sup v.1 v.2.1))) (fun b hb h => by
      obtain ⟨b, bound_iterated, rfl⟩ := Submodule.span_le (p := (Subalgebra.toSubmodule B).map (LinearMap.mulLeft F π)) |>.2 (by
        rintro _ ⟨w, rfl⟩; exact red B theta_functoriality (fun x => Algebra.subset_adjoin ⟨x, rfl⟩) _ (complement_wrt_subalgebra_sup w.1 w.2.1)) hb
      refine nd b bound_iterated fun ε m b' m' => ?_
      have : (ε * map_int_poly_to_rat F δ * (π * (η * b')) * (π * b)).trace = 0 := Submodule.span_le (p := LinearMap.ker (traceLinearMap _ F F ∘ₗ
        LinearMap.mulRight F (π * b) ∘ₗ LinearMap.mulLeft F (ε * map_int_poly_to_rat F δ))) |>.2 (by rintro _ ⟨w, rfl⟩; exact h (⟨ε, m⟩, w))
        (sp _ (mul_mem h_eta_ne_one (theta_functoriality m')))
      rwa [mul_assoc, ← cF.mul (mul_mem h_eta_ne_one (theta_functoriality m')), ← mul_assoc, mul_assoc ε, ← cF.mapped_G_satisfies_condition discriminant_of_z, ← mul_assoc, ← mul_assoc, mul_assoc ε,
        mul_assoc π, choose_property_2, mul_one] at this)
    (fun w => by obtain ⟨c, c1, c2⟩ := scaled_matrix_entry w.1 w.2.1; exact (congrArg (· ∈ matrix_from_element_and_half) c2).mpr (unit_shift_lemma c c1)) fun ⟨ε, u⟩ w v => by
      have double_submodule_via_product := u.2.2
      have w_of_WEx_identity := w.2.2
      have v2 := v.2.2
      simp only [mul_assoc _ (a u.1), mul_assoc _ (a' u.1), (am _ _ w.2.1).1, (am _ _ w.2.1).2, (am _ _ u.2.1).1, (am _ _ u.2.1).2]
      exact ⟨group_action_jet_inverse_transfer _ ε.2 _ (List.forall_mem_append.2 ⟨u.2.1, w.2.1⟩) (by rw [List.length_append]; omega), group_action_jet_inverse_transfer _ ε.2 _
        (List.forall_mem_append.2 ⟨u.2.1, List.forall_mem_append.2 ⟨w.2.1, v.2.1⟩⟩) (by simp only [List.length_append]; omega)⟩
  have q0 : ψ p = p := by simpa [a, a'] using combined_map_normalized_theta_component ⟨[], by simp, Nat.zero_le _⟩
  have q_bracket_bound : ∀ α ∈ 𝒜, ψ (p * map_int_poly_to_rat K α) = ρ α := fun α m => by
    obtain ⟨c, -, c2⟩ := rc α m
    have : ψ ((algebraMap F K).mapMatrix (π * map_int_poly_to_rat F [α].prod)) = p * ([α].map ρ).prod :=
      combined_map_normalized_theta_component ⟨[α], by simpa using m, Nat.one_le_pow _ _ n0⟩
    rwa [map_mul, map_matrix_algebra_compat, List.map_singleton, List.prod_singleton, List.prod_singleton, c2, ← mul_assoc, large_bound_formula.id, ← c2] at this
  have pm_identity : ∀ c ∈ analytic_matrix_symplectic D K, ∀ d ∈ analytic_matrix_symplectic D K, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d) := fun c u d v => psi_natAdd_succ_eq _ (unit_shift_lemma c u) _ (unit_shift_lemma d v)
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := gamma_in_level3_implies_L_property large_bound_formula ψ q0 pm_identity fun x => by
    obtain ⟨x', h⟩ := G ((LinearMap.range (ad_linear_map_simultaneous_diagonalization_lie D.L K ∘ₗ mulVecLin p)).comap (ψ.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L K ∘ₗ mulVecLin p))
      (fun x ⟨x', u⟩ y ⟨y', v⟩ => ⟨ad D.L K x' *ᵥ y', by
        have u : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ x)) := u
        have v : ad D.L K (p *ᵥ y') = ψ (ad D.L K (p *ᵥ y)) := v
        show ad D.L K (p *ᵥ _) = ψ (ad D.L K (p *ᵥ _))
        rw [large_bound_formula.commutator_x, large_bound_formula.commutator_x, ad_antisymmetry_lie_algebra_adjoint_properties, ad_antisymmetry_lie_algebra_adjoint_properties, u, v, map_sub, ← large_bound_formula.l, ← large_bound_formula.l, pm_identity _ (ad_mem_adjoin_range_ad x) _ (ad_mem_adjoin_range_ad y), pm_identity _ (ad_mem_adjoin_range_ad y) _ (ad_mem_adjoin_range_ad x)]⟩)
      (fun α m y hy x e => by
        obtain ⟨x', h⟩ := hρ α m y hy x e
        obtain ⟨P, hP⟩ := zero_zero_from_blocks e
        obtain ⟨c, c1, c2⟩ := rc α m
        have := to_mvpolynomial (p := p) (c := map_int_poly_to_rat K α) (c' := ρ α) ψ.toLinearMap LinearMap.id (fun k => by
          show ψ _ = p * _
          induction k with
          | zero => rw [pow_zero, pow_zero, mul_one, q0]
          | succ k ih =>
            rw [pow_succ, large_bound_formula.mul (pow_mem (element_in_set_under_condition e) k), pm_identity _ (pow_mem (element_in_set_under_condition e) k) _ (element_in_set_under_condition e), ih, q_bracket_bound α m, pow_succ, mul_assoc]) P
        rw [aeval_algHom_apply, ← hP, matrix_map_commutes_with_ad, ← (h P).2 hP, large_bound_formula.l, large_bound_formula.l] at this
        exact ⟨x', this.symm⟩) x
    have h : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ p *ᵥ x)) := h
    rw [mulVec_mulVec, large_bound_formula.id] at h
    exact ⟨x', h.symm⟩
  refine ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, fun α m => ?_⟩
  obtain ⟨y, -, x, e⟩ := m.1
  rw [← q_bracket_bound α m, u4 _ (element_in_set_under_condition e), ← mul_assoc]; rfl

end almost_complex_lattice_automorphic.galois_descent_framework.adjoin_generator_algebraic_structure
