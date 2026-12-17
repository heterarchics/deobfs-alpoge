import Proofs.killing_form_lie_extension
import Proofs.cartan_subalgebra_killing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.W
open Matrix Module almost_complex_lattice_automorphic.L
open Lie (Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : structure_alt_jac n} {K F ι : Type} [Field K] [Field F] [Fintype ι] {O : ValuationSubring K}
  {φ : O →+* F} {hs : Function.Surjective φ}

theorem aeval_commutes_with_ring_hom_killing_form_and_lie_extension {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a : R) (p : Polynomial ℤ) :
    Polynomial.aeval (f a) p = f (Polynomial.aeval a p) := Polynomial.aeval_algHom_apply f.toIntAlgHom a p

theorem P_idempotent {e : Fin n → sq_matrix n K} (he : CompleteOrthogonalIdempotents e) (i : ∀ χ, entries_in_ring O (e χ)) {A : sq_matrix n K}
    (a : A ∈ Submodule.span K (Set.range e)) : (∀ c, bounded_representation_data c A → entries_in_ring O A) ∧
      (∀ B ∈ Submodule.span K (Set.range e), A * B = B * A) ∧ ∃ B, B * A * A = A := by
  let ψ := AlgHom.ofLinearMap (Fintype.linearCombination K e) (by simp [Fintype.linearCombination_apply, he.complete])
    fun a b => by simp [Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum, he.mul_eq, smul_smul, mul_comm]
  rw [← Fintype.range_linearCombination] at a ⊢
  obtain ⟨a, rfl : ψ a = A⟩ := a
  refine ⟨fun c z => show ∑ χ, a χ • e χ ∈ O.toSubring.matrix from sum_mem fun χ _ j k => ?_, ?_, ψ a⁻¹, ?_⟩
  · have := map_mul ψ (Polynomial.aeval a (over_implies c)) (Pi.single χ 1)
    rw [show ψ (Polynomial.aeval a (over_implies c)) = 0 from (Polynomial.aeval_algHom_apply (ψ.restrictScalars ℤ) a _).symm.trans z,
      zero_mul, ← Pi.single_mul_right, mul_one] at this
    refine (smul_eq_zero.1 ((Fintype.linearCombination_apply_single K e _ _).symm.trans this)).elim
      (fun z => O.mul_mem (a χ) _ ?_ (i χ j k)) fun z => by simp [z]
    simp only [map_prod, map_sub, Polynomial.aeval_X, eq_intCast, map_intCast, Finset.prod_apply,
      Finset.prod_eq_zero_iff] at z
    exact z.elim fun l p => (sub_eq_zero.1 p.2).symm ▸ intCast_mem O l
  · rintro _ ⟨b, rfl⟩
    exact (map_mul ψ a b).symm.trans ((congrArg ψ (mul_comm a b)).trans (map_mul ψ b a))
  · rw [← map_mul, ← map_mul]
    exact congrArg ψ (funext fun χ => inv_mul_mul_self (a χ))

theorem valuation_integral_basis_existence (d : vec_2 n K →ₗ[K] ι → K) (V : theta_function_properties_trace_identities_and_valuation_bounds n K) (h : ∀ m ∈ V, (∀ i, d m i ∈ O) → ∃ a : vec_2 n O, O.subtype ∘ a ∈ V ∧
    ∀ i, O.valuation (d (m - O.subtype ∘ a) i) < 1) :
    ∃ e : ι → vec_2 n O, (∀ q, O.subtype ∘ e q ∈ V) ∧ ∀ m ∈ V, d m = d (∑ q, d m q • O.subtype ∘ e q) := by
  obtain ⟨σ, s1, s2⟩ := theta_image_set O LinearMap.id (fun _ h => h) (V.map d)
  let j := (Algebra.linearMap O K).compLeft (Fin n)
  choose e e1 e2 using fun q => Submodule.le_of_le_smul_of_le_jacobson_bot (N := ((V.restrictScalars O).comap j).map
    (d.restrictScalars O ∘ₗ j)) (Submodule.fg_span (Set.finite_range σ)) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => by
      obtain ⟨⟨m, p, r⟩, i⟩ := s1 q
      obtain ⟨a, a1, a2⟩ := h m p (r ▸ i)
      rw [← r, ← add_sub_cancel (O.subtype ∘ a) m, map_add, s2 (d (m - _)) ⟨_, sub_mem p a1, rfl⟩]
      exact Submodule.add_mem_sup ⟨a, a1, rfl⟩ (sum_mem fun p _ => Submodule.smul_mem_smul (r := (⟨_,
        (O.valuation_le_one_iff _).1 (a2 p).le⟩ : O)) ((O.valuation_lt_one_iff _).2 (a2 p)) (Submodule.subset_span ⟨p, rfl⟩))))
    (Submodule.subset_span ⟨q, rfl⟩)
  refine ⟨e, e1, fun m p => (s2 _ ⟨m, p, rfl⟩).trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul, ← e2]; rfl

theorem submodule_surjectivity (W : Submodule F (ι → F)) : ∃ V, truncated_composition_in_kernel φ hs V = W := by
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := Submodule.exists_fun_fin_finrank_span_eq F (W : Set (ι → F))
  choose b hb using fun j => hs.comp_left (f j)
  refine ⟨Submodule.span K (Set.range fun j => O.subtype ∘ b j), le_antisymm ?_ ((f2.trans W.span_eq).ge.trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨b j, Submodule.subset_span ⟨j, rfl⟩, hb j⟩)))⟩
  rintro _ ⟨a, m, rfl⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 m
  obtain rfl | z := eq_or_ne c 0
  · exact (congrArg (· ∈ W) (funext fun i => (congrArg φ (Subtype.ext (by simpa using (congrFun e i).symm))).trans
      (map_zero φ))).mpr (zero_mem W)
  obtain ⟨j, p, q⟩ := algebraic_fixed_point (O := O) z
  have r : ∀ i, ((∑ k, ⟨_, q k⟩ * b k i : O) : K) = (c j)⁻¹ * a i := fun i => by
    simp [show (a i : K) = _ from (congrFun e i).symm, Finset.mul_sum, mul_assoc]
  have s : ∀ i, φ (∑ k, ⟨_, q k⟩ * b k i) = (∑ k, φ ⟨_, q k⟩ • f k) i := fun i => by simp [← hb]
  have w := sum_mem (t := .univ) fun k _ => W.smul_mem (φ ⟨_, q k⟩) (f1 k)
  obtain t | t := O.mem_or_inv_mem (c j)
  · exact (congrArg (· ∈ W) (funext fun i => (congrArg _ (s i).symm).trans ((map_mul φ _ _).symm.trans (congrArg φ
      (Subtype.ext ((congrArg _ (r i)).trans (mul_inv_cancel_left₀ p _))))))).mp (W.smul_mem (φ ⟨_, t⟩) w)
  have u : ∑ k, φ ⟨_, q k⟩ • f k = φ ⟨_, t⟩ • φ ∘ a := funext fun i => (s i).symm.trans ((congrArg φ
    (Subtype.ext (r i))).trans (map_mul φ ⟨_, t⟩ _))
  refine (W.smul_mem_iff fun z => one_ne_zero ((map_one φ).symm.trans (.trans (congrArg φ (Subtype.ext
    (inv_mul_cancel₀ p).symm)) (Fintype.linearIndependent_iff.1 l_fixes_vector_c _ (u.trans (smul_eq_zero_of_left z _)) j)))).1 (u ▸ w)

variable (O) in
omit [Fintype ι] in
def smul_degree_class (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < 1
variable [DecidableEq ι]
variable (O) in
def weight_lattice_closure {G : Type} [Group G] (v : G → Matrix ι ι K) (B : Set (Matrix ι ι K)) : Prop := ∀ W : Submodule K (ι → K), ∃ E,
  entries_in_ring O E ∧ (∀ w, E *ᵥ w ∈ W) ∧ (∀ w ∈ W, E *ᵥ w = w) ∧ ∀ s : ι → G, (∀ γ, ∃ i, smul_degree_class O ((1 - E) * v ((s i)⁻¹ * γ) * E) ∧
    smul_degree_class O ((1 - E) * v (γ⁻¹ * s i) * E)) → ∀ x ∈ B, entries_in_ring O x → smul_degree_class O ((1 - E) * x * E)
theorem select_index_from_sum {A : Matrix ι ι K} (h : entries_in_ring O A) : ∃ a, O.subtype.mapMatrix a = A := ⟨of fun i j => ⟨_, h i j⟩, rfl⟩

theorem small_truncation_span {G : Type} [Group G] (m : G →* Matrix ι ι O) {B : LieSubalgebra K (Matrix ι ι K)}
    (o : weight_lattice_closure O (fun γ => O.subtype.mapMatrix (m γ)) B) (W : Submodule F (ι → F))
    (c : (Set.range fun γ => W.map (φ.mapMatrix (m γ)).mulVecLin).encard ≤ Fintype.card ι) :
    ∀ x ∈ extend_lie_subalgebra_matrices φ hs B, W.map x.mulVecLin ≤ W := by
  rintro _ ⟨x, p, rfl⟩
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact fun w _ => Subsingleton.elim 0 w ▸ zero_mem W
  obtain ⟨V, rfl⟩ := submodule_surjectivity (hs := hs) W
  obtain ⟨E, e0, e1, e2, o⟩ := o V
  obtain ⟨E, rfl⟩ := select_index_from_sum e0
  have r1 : ∀ w, φ.mapMatrix E *ᵥ w ∈ truncated_composition_in_kernel φ hs V := hs.comp_left.forall.2 fun w =>
    ⟨E *ᵥ w, ring_hom_map_matVec_mul O.subtype E w ▸ e1 _, ring_hom_map_matVec_mul φ E w⟩
  have r2 : ∀ w ∈ truncated_composition_in_kernel φ hs V, φ.mapMatrix E *ᵥ w = w := by
    rintro _ ⟨w, q, rfl⟩
    exact (ring_hom_map_matVec_mul φ E w).symm.trans (congrArg _ (Subtype.val_injective.comp_left ((ring_hom_map_matVec_mul O.subtype E w).trans (e2 _ q))))
  have st : ∀ A, smul_degree_class O ((1 - O.subtype.mapMatrix E) * O.subtype.mapMatrix A * O.subtype.mapMatrix E) ↔
      (truncated_composition_in_kernel φ hs V).map (φ.mapMatrix A).mulVecLin ≤ truncated_composition_in_kernel φ hs V := fun A => by
    rw [← map_one O.subtype.mapMatrix, ← map_sub, ← map_mul, ← map_mul]
    refine ((forall₂_congr fun i j => (phi_zero_iff_valuation_lt_one φ hs).symm).trans (Matrix.ext_iff (M := φ.mapMatrix _) (N := 0))).trans ?_
    simp only [map_mul, map_sub, map_one, ext_iff_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, sub_eq_zero]
    exact ⟨fun h _ ⟨w, q, e⟩ => e ▸ r2 w q ▸ (congrArg (· ∈ _) (h w)).mpr (r1 _), fun h w => (r2 _ (h ⟨_, r1 w, rfl⟩)).symm⟩
  obtain ⟨f, -, i⟩ := (Set.finite_of_encard_le_coe c).exists_injOn_of_encard_le (t := (Set.univ : Set ι)) (by simpa using c)
  have k : ∀ a b : G, (truncated_composition_in_kernel φ hs V).map (φ.mapMatrix (m a)).mulVecLin = (truncated_composition_in_kernel φ hs V).map (φ.mapMatrix (m b)).mulVecLin →
      (truncated_composition_in_kernel φ hs V).map (φ.mapMatrix (m (a⁻¹ * b))).mulVecLin ≤ truncated_composition_in_kernel φ hs V := fun a b e => by
    rw [map_mul, map_mul, mulVecLin_mul, Submodule.map_comp, ← e, ← Submodule.map_comp, ← mulVecLin_mul, ← map_mul,
      ← map_mul, inv_mul_cancel, map_one, map_one, mulVecLin_one, Submodule.map_id]
  refine (st x).1 (o (Function.invFun fun γ => f ((truncated_composition_in_kernel φ hs V).map (φ.mapMatrix (m γ)).mulVecLin)) (fun γ => ?_) _ p
    fun i j => (x i j).2)
  have := i ⟨_, rfl⟩ ⟨γ, rfl⟩ (Function.invFun_eq (f := fun γ => f ((truncated_composition_in_kernel φ hs V).map (φ.mapMatrix (m γ)).mulVecLin)) ⟨γ, rfl⟩)
  exact ⟨_, (st _).2 (k _ _ this), (st _).2 (k _ _ this.symm)⟩

variable [CharZero K]
def proj_first_component (τ : vec_2 n K →ₗ[K] Matrix ι ι K) {V : theta_function_properties_trace_identities_and_valuation_bounds n K} (s : Sub L V)
    (h : ∀ x ∈ V, ∀ y ∈ V, τ (ad L K x *ᵥ y) = τ x * τ y - τ y * τ x) : block_extract_lower_right s →ₗ⁅K⁆ Matrix ι ι K :=
  ⟨τ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem killing_form_implies_semisimple {τ : vec_2 n K →ₗ[K] Matrix ι ι K} {V : theta_function_properties_trace_identities_and_valuation_bounds n K} {s : Sub L V} {h} (i : ∀ x ∈ V, τ x = 0 → x = 0)
    (k : LieAlgebra.IsKilling K (proj_first_component τ s h).range) : is_killing_subalgebra L V := is_killing_implies_killing s ((proj_first_component τ s h).equivRangeOfInjective
  ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (i _ x.2 z))).symm.isKilling
omit [CharZero K] in
theorem semisimple_sup_of_orthogonal {A B : theta_function_properties_trace_identities_and_valuation_bounds n K} (a : is_killing_subalgebra L A) (b : is_killing_subalgebra L B) (c : ∀ x ∈ A, ∀ y ∈ B, ad L K x *ᵥ y = 0) : is_killing_subalgebra L (A ⊔ B) := by
  have k : ∀ x ∈ A, ∀ y ∈ B, ∀ x' ∈ A, ∀ y' ∈ B, ad L K (x + y) *ᵥ (x' + y') = ad L K x *ᵥ x' + ad L K y *ᵥ y' :=
    fun x p y q x' p' y' q' => by simp [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, c x p y' q', ad_antisymmetric_simultaneous_diagonalization_lie y x', c x' p' y q]
  refine ⟨fun _ m _ l => ?_, fun _ m h => ?_⟩ <;> obtain ⟨x, p, x', p', rfl⟩ := Submodule.mem_sup.1 m
  · obtain ⟨y, q, y', q', rfl⟩ := Submodule.mem_sup.1 l
    exact (congrArg (· ∈ _) (k x p x' p' y q y' q')).mpr (Submodule.add_mem_sup (a.1 x p y q) (b.1 x' p' y' q'))
  have h := fun y q y' q' => ((congrArg _ (k x p x' p' y q y' q')).trans (k x p x' p' _ (a.1 x p y q) _
    (b.1 x' p' y' q'))).symm.trans (h _ (Submodule.add_mem_sup q q'))
  rw [a.2 x p fun y q => by simpa [Lie.commutator_x] using h y q 0 (zero_mem B), b.2 x' p' fun y q => by
    simpa [Lie.commutator_x] using h 0 (zero_mem A) y q, add_zero]

variable [CharZero F] [IsAlgClosed K]
theorem killing_form_extension {τ : vec_2 n K →ₗ[K] Matrix ι ι K} {V : theta_function_properties_trace_identities_and_valuation_bounds n K} (s : is_killing_subalgebra L V) (h) {t : K} (ht : t ∉ O)
    (u : ∀ x ∈ V, (∀ a ∈ V, entries_in_ring O (τ a) → (τ x * τ a).trace ∈ O) → entries_in_ring O (τ x)) :
    LieAlgebra.IsKilling F (extend_lie_subalgebra_matrices φ hs (proj_first_component τ s.1 h).range) :=
  killing_form_is_killing_over_extension ht _ (fun Q q _ ⟨x, e⟩ => e ▸ s.lift_uniqueness_mod_p (Q := Q.comap τ) (fun a p b r => (congrArg (· ∈ Q) (h a p b r)).mpr
    (q _ ⟨⟨a, p⟩, rfl⟩ _ ⟨⟨b, r⟩, rfl⟩)) x.2) (by rintro _ ⟨x, rfl⟩ a; exact u _ x.2 fun y p => a _ ⟨⟨y, p⟩, rfl⟩)

include hs in
theorem ultralimit (over_morphism_component_properties : cartan_criterion_group_invariant_lie_adjoint_and_bilinear_forms) {J} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (hQ : ∀ q : ℚ, (q : K) ∈ O) {t : K} (ht : t ∉ O) {c₀ : ℕ} {U : theta_function_properties_trace_identities_and_valuation_bounds n K}
    (d : Loc L ι c₀ O 1 U) (o : weight_lattice_closure O (fun γ : d.Γ => γ.1.2.1) (d.ρ '' U)) : good_action_structure L O 1 U := by
  obtain ⟨Z, 𝔢, 𝔰, e, ρ, Γ, ⟨⟨orthogonal_complement_factorization, alg_struct, cod_restrict_ring_hom, le⟩, ⟨nat_matrix_to_int, c_i_in_E⟩, it, fx⟩, ⟨he, i_e_anticommutation, 𝔱, drop_prefix_x, existence_of_torsion_free_subalgebra, cartan_element_bracket_action⟩, ⟨_, sub_zero_one⟩, ⟨inj, rep⟩, grp⟩ := d
  dsimp only at o
  replace orthogonal_complement_factorization := implies_killing orthogonal_complement_factorization
  replace alg_struct := implies_killing alg_struct
  replace cod_restrict_ring_hom := implies_killing cod_restrict_ring_hom
  simp only [good_action_structure, one_smul] at i_e_anticommutation rep sub_zero_one ⊢
  have := root_map_closed_map φ hs
  have nat_log_eval : Function.Injective (O.subtype.mapMatrix (m := ι)) := map_injective Subtype.val_injective
  have p_lifts_to_ring : ∀ {x : vec_2 n K}, monotone_predicate_le O x → ∃ a, O.subtype ∘ a = x := fun h => ⟨fun i => ⟨_, h i⟩, rfl⟩
  have a1 : ∀ {x : vec_2 n K}, monotone_predicate_le O x → entries_in_ring O (ad L K x) := fun h => (p_lifts_to_ring h).elim fun a e i j =>
    e ▸ map_ad_map O.subtype a ▸ (ad L O a i j).2
  have tr : ∀ {A B : sq_matrix n K}, entries_in_ring O A → entries_in_ring O B → (A * B).trace ∈ O := fun a b =>
    sum_mem fun i _ => mul_mem (S := Subring _) (s := O.toSubring.matrix) a b i i
  have a2 : ∀ {x : vec_2 n K}, entries_in_ring O (ad L K x) → monotone_predicate_le O x := fun {x} h => one_smul K x ▸ nondegenerate_form_lifted (V := ⊤) (φ := φ) (hs := hs)
    (fun y _ a => trivial_kernel_implies_zero_killing_form_and_lie_extension left_kernel_of_one_minus_eps fun z _ => (dot_product_symmetry z y).trans (a z ((hs.comp_left z).imp fun _ e => ⟨trivial, e⟩))) x trivial
    fun a _ p => ad_trace_bilinear_form (L := L) x a ▸ tr h (a1 p)
  have a3 : ∀ s ∈ 𝔱 ⊔ Z, ∀ c, bounded_representation_data c (ad L K s) → monotone_predicate_le O s := fun s m c z => a2 ((P_idempotent he i_e_anticommutation (cartan_element_bracket_action s m)).1 c z)
  have or : ∀ u ∈ U, ∀ a ∈ 𝔢, u ⬝ᵥ transpose_relation L K *ᵥ a = 0 := fun u p a q => (dot_product_symmetry u a).trans (orthogonal_complement_factorization.lift_uniqueness_mod_p (Q := perm_cond_apply L u)
    (fun a p' b _ => (ad_skew_orthogonality a b u).trans (by rw [show ad L K a *ᵥ u = 0 from c_i_in_E a p' u p]; simp)) q :)
  obtain ⟨π, p1, p2⟩ : ∃ π : End K (vec_2 n K), (∀ a ∈ 𝔢, π a = 0) ∧ ∀ u ∈ U, π u = u := by
    obtain ⟨C, l, c⟩ := (Submodule.disjoint_def.2 fun x p q => alg_struct.2 x q fun y r => c_i_in_E x p _ (alg_struct.1 x q y r)).exists_isCompl
    exact ⟨.ofIsCompl c 0 U.subtype, fun a p => LinearMap.ofIsCompl_apply_left c ⟨a, l p⟩,
      fun a p => LinearMap.ofIsCompl_apply_right c ⟨a, p⟩⟩
  have two_pow_le_ack_three : ∀ s ∈ 𝔢 ⊔ U, π s ∈ U ∧ s - π s ∈ 𝔢 ∧ (monotone_predicate_le O s → monotone_predicate_le O (π s)) ∧
      ∀ s' ∈ 𝔢 ⊔ U, π (ad L K s *ᵥ s') = ad L K (π s) *ᵥ π s' := fun s m => by
    obtain ⟨a, p, u, q, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, p1 a p, p2 u q, zero_add, add_sub_cancel_right]
    refine ⟨q, p, fun h i => (add_mem_cancel_left (sub_zero_one a p (fun b r w => ?_) i)).1 (h i), fun s m => ?_⟩
    · have := ad_trace_bilinear_form (L := L) _ b ▸ tr (a1 h) (a1 w)
      rwa [add_dotProduct, or u q b r, add_zero] at this
    obtain ⟨b, r, v, w, rfl⟩ := Submodule.mem_sup.1 m
    simp [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie u b, show ad L K b *ᵥ u = 0 from c_i_in_E b r u q, p1 b r, p2 v w,
      show ad L K a *ᵥ v = 0 from c_i_in_E a p v w, show π (ad L K a *ᵥ b) = 0 from p1 _ (orthogonal_complement_factorization.1 a p b r),
      show π (ad L K u *ᵥ v) = ad L K u *ᵥ v from p2 _ (alg_struct.1 u q v w)]
  have hU : 𝔰.map π ≤ U := fun _ ⟨s, m, e⟩ => e ▸ (two_pow_le_ack_three s (le m)).1
  have sh : Sub L (𝔰.map π) := by
    rintro _ ⟨s, m, rfl⟩ _ ⟨s', m', rfl⟩
    exact ⟨_, cod_restrict_ring_hom.1 s m s' m', (two_pow_le_ack_three s (le m)).2.2.2 s' (le m')⟩
  have transformed_cubic : ∀ γ ∈ Γ, ∀ x ∈ 𝔰.map π, γ.1.1 *ᵥ x ∈ 𝔰.map π := fun γ a x m => by
    obtain ⟨g1, g2, -⟩ := (grp γ a).2.2 x (hU m)
    obtain ⟨s, m, rfl⟩ := m
    obtain ⟨s, m, b, q, r⟩ := Submodule.mem_sup.1 (g2 (sub_sub_cancel s (π s) ▸ sub_mem (Submodule.mem_sup_left m)
      (Submodule.mem_sup_right (two_pow_le_ack_three s (le m)).2.1)))
    exact ⟨s, m, by rw [← p2 _ g1, ← r, map_add, p1 b q, add_zero]⟩
  obtain ⟨τ, t1⟩ : ∃ τ : vec_2 n F →ₗ[F] Matrix ι ι F, ∀ a t, O.subtype ∘ a ∈ U → O.subtype.mapMatrix t = ρ (O.subtype ∘ a) →
      φ.mapMatrix t = τ (φ ∘ a) := by
    obtain ⟨f, f1, f2⟩ := theta_image_set O LinearMap.id (fun _ h => h) U
    choose R hR using fun p => select_index_from_sum ((rep _ (f1 p).1).2.1 (f1 p).2)
    refine ⟨Fintype.linearCombination F fun p => φ.mapMatrix (R p), fun a t m q => ?_⟩
    rw [show t = ∑ p, a p • R p from nat_log_eval (by
      rw [q, f2 _ m, map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, ← hR]; rfl), map_sum]
    exact Finset.sum_congr rfl fun p _ => Matrix.ext fun _ _ => map_mul φ _ _
  have t2 := fun (a : vec_2 n O) (m : O.subtype ∘ a ∈ 𝔰.map π) => select_index_from_sum ((rep _ (hU m)).2.1 fun i => (a i).2)
  have sum_bounded_by_next_growth : ∀ x ∈ truncated_composition_in_kernel φ hs (𝔰.map π), ∀ y ∈ truncated_composition_in_kernel φ hs (𝔰.map π), τ (ad L F x *ᵥ y) = τ x * τ y - τ y * τ x := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    obtain ⟨s, u⟩ := t2 a p
    obtain ⟨t, v⟩ := t2 b q
    rw [← t1 a s (hU p) u, ← t1 b t (hU q) v, ← map_mul, ← map_mul, ← map_sub, ← ad_L_mul_map_ring_hom]
    exact (t1 _ _ (ad_L_mul_map_ring_hom O.subtype a b ▸ hU (sh _ p _ q)) (by
      rw [map_sub, map_mul, map_mul, u, v, ad_L_mul_map_ring_hom]; exact ((rep _ (hU p)).1 _ (hU q)).symm)).symm
  have := cod_restrict_ring_hom.transpose_relation
  have tt : ∀ x ∈ 𝔱, ∀ y ∈ 𝔱, ad L K x *ᵥ y = 0 := fun x p y q => ad_trivial_kernel left_kernel_of_one_minus_eps ((ad_antisymmetry_lie_algebra_adjoint_properties x y).trans (sub_eq_zero.2
    ((P_idempotent he i_e_anticommutation (cartan_element_bracket_action x (Submodule.mem_sup_left p))).2.1 _ (cartan_element_bracket_action y (Submodule.mem_sup_left q)))))
  let H : LieSubalgebra K (block_extract_lower_right cod_restrict_ring_hom.1) := ⟨𝔱.comap 𝔰.subtype, fun p q => (congrArg (· ∈ 𝔱) (tt _ p _ q)).mpr (zero_mem _)⟩
  have := torus_is_cartan_subalgebra (H := H) (fun x p y q => Subtype.ext (tt _ p _ q)) fun y a => existence_of_torsion_free_subalgebra _ y.2 fun x p => (ad_antisymmetric_simultaneous_diagonalization_lie _ x).trans
    (neg_eq_zero.2 ((P_idempotent he i_e_anticommutation (cartan_element_bracket_action x (Submodule.mem_sup_left p))).2.2.elim fun B r => by
      rw [← r, ← mulVec_mulVec, ← mulVec_mulVec]
      exact (congrArg (B *ᵥ ·) (congrArg Subtype.val (a ⟨x, drop_prefix_x p⟩ p))).trans (mulVec_zero B)))
  obtain ⟨κ, _, ⟨b⟩⟩ := ext_galois_basis H
  let σ := proj_first_component (ρ ∘ₗ π) cod_restrict_ring_hom.1 fun x p y q => (congrArg ρ ((two_pow_le_ack_three x (le p)).2.2.2 y (le q))).trans
    ((rep _ (two_pow_le_ack_three x (le p)).1).1 _ (two_pow_le_ack_three y (le q)).1)
  have ih := fun i => (two_pow_le_ack_three _ (le (b.h i).2)).2.2.1 ((sigma_basis_commuting_invariant_vectors b (proj_first_component (ad_linear_map_simultaneous_diagonalization_lie L K) cod_restrict_ring_hom.1 fun x _ y _ => ad_antisymmetry_lie_algebra_adjoint_properties x y) i).elim
    (a3 _ (Submodule.mem_sup_left (b.h' i).2)))
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := cartan_decomposition_via_matrix_map b σ (φ := φ) (hs := hs) hQ fun i => (rep _ (two_pow_le_ack_three _ (le (b.h i).2)).1).2.1 (ih i)
  choose m hm using fun γ : Γ => select_index_from_sum (grp _ γ.2).2.1
  let m' : Γ →* Matrix ι ι O := ⟨⟨m, nat_log_eval ((hm 1).trans (map_one _).symm)⟩, fun a b => nat_log_eval (by rw [map_mul, hm, hm, hm]; rfl)⟩
  have matrix_conjugate : ∀ (γ : Γ) t, ∀ x ∈ 𝔰.map π, O.subtype.mapMatrix t = ρ x →
      O.subtype.mapMatrix (m γ * t * m γ⁻¹) = ρ (γ.1.1.1 *ᵥ x) := fun γ t x p q => by
    rw [map_mul, map_mul, q, hm, hm, ((grp _ γ.2).2.2 x (hU p)).2.2]
    exact γ.1.2.mul_inv_cancel_right _
  obtain ⟨q_bracket_bound, pm_identity⟩ := over_morphism_component_properties F ι (extend_lie_subalgebra_matrices φ hs (H.map σ)) (proj_first_component τ (ad_action_preserved_under_extension sh) sum_bounded_by_next_growth).range (extend_lie_subalgebra_matrices φ hs σ.range) _
    (φ.mapMatrix.toMonoidHom.comp m').toHomUnits.range (killing_form_extension (φ := φ) (hs := hs) alg_struct (fun x p => (rep x p).1) ht
      fun x p => (rep x p).2.2)
    (fun x p => (Submodule.span_le (p := (proj_first_component τ (ad_action_preserved_under_extension sh) sum_bounded_by_next_growth).range.toSubmodule)).2 (by
      rintro _ ⟨i, T, q, rfl⟩
      obtain ⟨a, r⟩ := p_lifts_to_ring (ih i)
      exact ⟨⟨_, a, ⟨_, (b.h i).2, r.symm⟩, rfl⟩, (t1 a T (r ▸ (two_pow_le_ack_three _ (le (b.h i).2)).1) (r ▸ q)).symm⟩) (bound_iterated x p))
    (by
      rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
      obtain ⟨t, q⟩ := t2 a p
      exact ⟨t, p.elim fun s r => ⟨⟨s, r.1⟩, (congrArg ρ r.2).trans q.symm⟩, t1 a t (hU p) q⟩)
    (fun _ ⟨t, ⟨s, p⟩, q⟩ => ⟨t, ⟨⟨_, (two_pow_le_ack_three _ (le s.2)).1⟩, p⟩, q⟩)
    (fun x p => Submodule.span_mono (by
      rintro _ ⟨i, T, q, rfl⟩
      exact ⟨⟨T, ⟨_, (b.h' i).2, q.symm⟩, rfl⟩, (sigma_basis_commuting_invariant_vectors b σ i).imp fun c z => (aeval_commutes_with_ring_hom_killing_form_and_lie_extension (φ.mapMatrix (m := ι)) T (over_implies c)).trans
        ((congrArg φ.mapMatrix (nat_log_eval ((aeval_commutes_with_ring_hom_killing_form_and_lie_extension _ T _).symm.trans (by rw [q, map_zero]; exact z)))).trans (map_zero _))⟩) (bound_iterated x p))
    (fun x p => ⟨by
      rintro ⟨t, ⟨y, q, r⟩, rfl⟩ _ ⟨t', ⟨y', q', r'⟩, rfl⟩
      rw [Ring.lie_def, ← map_mul, ← map_mul, show t' * t = t * t' from nat_log_eval (by
        rw [map_mul, map_mul, ← r, ← r']
        exact sub_eq_zero.1 ((σ.map_lie y' y).symm.trans ((congrArg σ (Subtype.ext (tt _ q' _ q))).trans (map_zero σ)))),
        sub_self], k_leq_R_bound x p⟩) card_le_two_pow_T
    (by
      rintro _ ⟨γ, rfl⟩
      have k : ∀ t, φ.mapMatrix (m γ * t * m γ⁻¹) = _ := fun t => (map_mul _ _ _).trans (congrArg (· * _) (map_mul _ _ _))
      constructor
      · rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
        obtain ⟨t, q⟩ := t2 a p
        obtain ⟨g, r⟩ := select_index_from_sum (grp _ γ.2).1
        have u : O.subtype ∘ (g *ᵥ a) = γ.1.1.1 *ᵥ (O.subtype ∘ a) := (ring_hom_map_matVec_mul _ g a).trans (congrArg (· *ᵥ _) r)
        exact ⟨⟨_, g *ᵥ a, u ▸ transformed_cubic _ γ.2 _ p, rfl⟩, (t1 _ _ (u ▸ hU (transformed_cubic _ γ.2 _ p)) (u ▸ matrix_conjugate γ t _ p q)).symm.trans
          ((k t).trans (congrArg (_ * · * _) (t1 a t (hU p) q)))⟩
      · rintro _ ⟨t, ⟨s, q⟩, rfl⟩
        obtain ⟨s', p, r⟩ := transformed_cubic _ γ.2 _ ⟨s.1, s.2, rfl⟩
        exact ⟨_, ⟨⟨s', p⟩, (congrArg ρ r).trans (matrix_conjugate γ t _ ⟨s.1, s.2, rfl⟩ q.symm).symm⟩, k t⟩)
    fun W c => small_truncation_span m' (B := (proj_first_component ρ alg_struct.1 fun x p => (rep x p).1).range) (fun V => (o V).imp fun E h => ⟨h.1, h.2.1, h.2.2.1, fun s a _ ⟨x, r⟩ => h.2.2.2 s
      (fun γ => (a γ).imp fun i p => by simp only [← hm]; exact p) _ ⟨x.1, x.2, r⟩⟩) W (le_trans (Set.encard_le_encard
        (by rintro _ ⟨γ, rfl⟩; exact ⟨_, ⟨γ, rfl⟩, rfl⟩)) c)
  obtain ⟨f, f1, f2⟩ := valuation_integral_basis_existence (O := O) (ι := ι × ι) ((LinearMap.pi fun p => entryLinearMap K K p.1 p.2) ∘ₗ ρ) (𝔰.map π)
    fun x p i => by
      obtain ⟨t, q⟩ := select_index_from_sum (A := ρ x) fun j k => i (j, k)
      obtain ⟨⟨_, a, r, rfl⟩, u⟩ := q_bracket_bound.ge ⟨t, p.elim fun s r => ⟨⟨s, r.1⟩, (congrArg ρ r.2).trans q.symm⟩, rfl⟩
      obtain ⟨t', q'⟩ := t2 a r
      refine ⟨a, r, fun j => show O.valuation (ρ _ j.1 j.2) < 1 from ?_⟩
      rw [map_sub, ← q, ← q', ← map_sub]
      exact (phi_zero_iff_valuation_lt_one φ hs).1 ((map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ ((t1 a t' (hU r) q').trans u) _ _).symm))
  have w_of_EE_identity : is_killing_subalgebra L (truncated_composition_in_kernel φ hs (𝔰.map π)) := killing_form_implies_semisimple (by
    rintro _ ⟨a, p, rfl⟩ z
    obtain ⟨t, q⟩ := t2 a p
    have := inj (hU p) (hU (sum_mem fun j _ => Submodule.smul_mem _ _ (f1 j))) (Matrix.ext fun i j => congrFun (f2 _ p) (i, j))
    rw [show a = ∑ j : ι × ι, t j.1 j.2 • f j from funext fun i => Subtype.ext ((congrFun this i).trans (by
      simp only [LinearMap.comp_apply, ← q]; simp))]
    have z : ∀ i j, φ (t i j) = 0 := congrFun₂ ((t1 a t (hU p) q).trans z)
    exact funext fun i => by simp [z]) (q_bracket_bound ▸ pm_identity)
  have w_of_WEx_identity : is_killing_subalgebra L (truncated_composition_in_kernel φ hs 𝔢) := killing_form_implies_semisimple (τ := ad_linear_map_simultaneous_diagonalization_lie L F) (s := ad_action_preserved_under_extension orthogonal_complement_factorization.1) (h := fun x _ y _ => ad_antisymmetry_lie_algebra_adjoint_properties x y)
    (fun x _ => ad_trivial_kernel left_kernel_of_one_minus_eps) (by
      refine (congrArg (fun S : LieSubalgebra F (sq_matrix n F) => LieAlgebra.IsKilling F S) (le_antisymm ?_ ?_)).mpr
        (killing_form_extension (φ := φ) (hs := hs) (τ := ad_linear_map_simultaneous_diagonalization_lie L K) orthogonal_complement_factorization (fun x _ y _ => ad_antisymmetry_lie_algebra_adjoint_properties x y) ht fun x p a => a1 (sub_zero_one x p fun y q r =>
          ad_trace_bilinear_form (L := L) x y ▸ a y q (a1 r)))
      · rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
        exact ⟨ad L O a, ⟨⟨_, p⟩, (map_ad_map (L := L) O.subtype a).symm⟩, map_ad_map φ a⟩
      · rintro _ ⟨t, ⟨⟨x, p⟩, q⟩, rfl⟩
        obtain ⟨a, rfl⟩ := p_lifts_to_ring (a2 (x := x) fun i j => (congrArg (· ∈ O) (congrFun₂ q i j)).mpr (t i j).2)
        obtain rfl : ad L O a = t := map_injective Subtype.val_injective ((map_ad_map O.subtype a).trans q)
        exact ⟨⟨_, a, p, rfl⟩, (map_ad_map (L := L) φ a).symm⟩)
  have l := sup_le_sup_left hU 𝔢
  have pm : 𝔢 ⊔ 𝔰.map π ≤ (𝔰.map π).comap π := sup_le (fun a p => (congrArg (· ∈ 𝔰.map π) (p1 a p)).mpr (zero_mem _))
    fun a p => (congrArg (· ∈ 𝔰.map π) (p2 a (hU p))).mpr p
  have mp : ∀ x ∈ 𝔢 ⊔ U, π x ∈ 𝔰.map π → x ∈ 𝔢 ⊔ 𝔰.map π := fun x p q =>
    sub_add_cancel x (π x) ▸ Submodule.add_mem_sup (two_pow_le_ack_three x p).2.1 q
  have ceil_t_pow := semisimple_sup_of_orthogonal orthogonal_complement_factorization alg_struct c_i_in_E
  have W_cubed_zero : truncated_composition_in_kernel φ hs 𝔢 ⊔ truncated_composition_in_kernel φ hs (𝔰.map π) = truncated_composition_in_kernel φ hs (𝔢 ⊔ 𝔰.map π) := le_antisymm (sup_le
    (fun _ a => a.imp fun _ p => ⟨Submodule.mem_sup_left p.1, p.2⟩) fun _ a => a.imp fun _ p =>
      ⟨Submodule.mem_sup_right p.1, p.2⟩) (by
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, q⟩ := p_lifts_to_ring ((two_pow_le_ack_three _ (l p)).2.2.1 fun i => (a i).2)
    exact sub_add_cancel (φ ∘ a) (φ ∘ c) ▸ Submodule.add_mem_sup ⟨a - c, (q ▸ (two_pow_le_ack_three _ (l p)).2.1 : _ - O.subtype ∘ c ∈ 𝔢),
      funext fun _ => map_sub φ _ _⟩ ⟨c, q ▸ pm p, rfl⟩)
  have := lift_preserves_property_probabilistic_independence_bounds hQ (fun x p y q => mp _ (ceil_t_pow.1 x (l p) y (l q)) ((congrArg (· ∈ 𝔰.map π) ((two_pow_le_ack_three x (l p)).2.2.2 y (l q))).mpr
    (sh _ (pm p) _ (pm q)))) (W_cubed_zero ▸ semisimple_sup_of_orthogonal w_of_WEx_identity w_of_EE_identity (by
      rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
      exact projection_preserves_zero (c_i_in_E _ p _ (hU q)))) (it.trans (Submodule.span_mono fun z a =>
        ⟨a.1, a3 z (Submodule.mem_sup_right a.1) _ a.2, _, a.2⟩)) left_kernel_of_one_minus_eps ceil_t_pow l (sup_assoc Z 𝔢 U ▸ nat_matrix_to_int) fun a h =>
    show _ ≤ LinearMap.ker (ad L K a).mulVecLin from sup_le (fun x p => h x (Submodule.mem_sup_right
      (Submodule.mem_sup_left p))) (fx a fun x p => h x (sup_le (sup_le_sup_left le_sup_left Z)
        (fun s q => Submodule.mem_sup_right (mp s (le q) ⟨s, q, rfl⟩)) p))
  refine fun x p h => one_smul K x ▸ this x (Submodule.mem_sup_right p) fun a q r => ?_
  rw [← sub_add_cancel a (π a), mulVec_add, dotProduct_add, or x p _ (two_pow_le_ack_three a q).2.1, zero_add]
  exact h _ (two_pow_le_ack_three a q).1 ((two_pow_le_ack_three a q).2.2.1 r)

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.W
