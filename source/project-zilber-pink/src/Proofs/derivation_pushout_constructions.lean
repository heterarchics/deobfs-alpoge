import Proofs.etale_ring_hom_coprime
import Proofs.derivation_kernel_subring
import Proofs.derivation_matrix_leibniz

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_integral_extension
open Matrix MvPolynomial almost_complex_lattice_automorphic.matrix_degree_bounded almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P
variable {A A' B Q R R' S S' ι Ω Ω' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing Q] [CommRing R] [CommRing R'] [CommRing S]
  [CommRing S'] {n N : ℕ}

def to_lex_ordering (φ : R →+* A) (d : jacobian_criterion_structure R) : R →+ A := .mk' (fun a => φ (d a)) fun a b => by rw [map_add, map_add]
theorem derivation_precompose_is_derivation (φ : R →+* A) (d : jacobian_criterion_structure R) : good_structure_bundle φ (to_lex_ordering φ d) := fun a b => by simp [to_lex_ordering, mul_comm]
def col_dot_symm (φ : R →+* A) (d : jacobian_criterion_structure A) : R →+ A := .mk' (fun a => d (φ a)) fun a b => by rw [map_add, map_add]
theorem derivation_postcompose_is_derivation (φ : R →+* A) (d : jacobian_criterion_structure A) : good_structure_bundle φ (col_dot_symm φ d) := fun a b => by simp [col_dot_symm, mul_comm]
section
variable (pushout_derivation_lifting : pushout_and_derivation_lifting)
include pushout_derivation_lifting
theorem pushout_existence_with_derivations (ψ : S →+* R) (ψ' : S →+* R') (τ : Ω → R) (τ' : Ω → R') : ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (η' : R' →+* Q),
    η.comp ψ = η'.comp ψ' ∧ (∀ o, η (τ o) = η' (τ' o)) ∧ η.range ⊔ η'.range = ⊤ ∧ (∀ (A : Type) [CommRing A] (ξ : R →+* A) (index_map_2 : R' →+* A),
      ξ.comp ψ = index_map_2.comp ψ' → (∀ o, ξ (τ o) = index_map_2 (τ' o)) → ∃ ζ : Q →+* A, ζ.comp η = ξ ∧ ζ.comp η' = index_map_2) ∧ ∀ δ δ', good_structure_bundle η δ → good_structure_bundle η' δ' →
      (∀ a, δ (ψ a) = δ' (ψ' a)) → (∀ o, δ (τ o) = δ' (τ' o)) → ∃ d : jacobian_criterion_structure Q, (∀ a, d (η a) = δ a) ∧ ∀ a, d (η' a) = δ' a := by
  obtain ⟨Q, _, η, η', e, g, -, -, u, d⟩ := pushout_derivation_lifting _ R R' (eval₂Hom ψ τ) (eval₂Hom ψ' τ')
  have x : ∀ o, η (τ o) = η' (τ' o) := fun o => by simpa using RingHom.congr_fun e (X o)
  refine ⟨Q, _, η, η', RingHom.ext fun a => by simpa using RingHom.congr_fun e (C a), x, g, fun A _ ξ index_map_2 a b => u A ξ index_map_2
    (ringHom_ext (fun r => by simpa using RingHom.congr_fun a r) fun o => by simpa using b o), fun δ δ' l l' a b => d δ δ' l l' fun f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C r => simpa using a r
  | add f g h k => simp only [map_add, h, k]
  | mul_X f o h => rw [map_mul (eval₂Hom ψ τ), map_mul (eval₂Hom ψ' τ'), l, l', h, eval₂Hom_X', eval₂Hom_X', b, x, show η _ = η' _ from RingHom.congr_fun e f]
theorem triple_pushout_existence (ψ : S →+* R) (μ : S →+* B) (ψ' : S' →+* R') (μ' : S' →+* B) (τ : Ω → R) (σ : Ω → B) (τ' : Ω' → R') (σ' : Ω' → B) :
    ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (β : B →+* Q) (η' : R' →+* Q), η.comp ψ = β.comp μ ∧ η'.comp ψ' = β.comp μ' ∧
      (∀ o, η (τ o) = β (σ o)) ∧ (∀ o, η' (τ' o) = β (σ' o)) ∧ η.range ⊔ β.range ⊔ η'.range = ⊤ ∧
      (∀ (ξ : R →+* ℂ) (z : B →+* ℂ) (index_map_2 : R' →+* ℂ), ξ.comp ψ = z.comp μ → index_map_2.comp ψ' = z.comp μ' → (∀ o, ξ (τ o) = z (σ o)) →
        (∀ o, index_map_2 (τ' o) = z (σ' o)) → ∃ ζ : Q →+* ℂ, ζ.comp η = ξ ∧ ζ.comp β = z ∧ ζ.comp η' = index_map_2) ∧
      ∀ (d : jacobian_criterion_structure R) (D : jacobian_criterion_structure B) δ', good_structure_bundle η' δ' → (∀ a, δ' (ψ' a) = β (D (μ' a))) →
        (∀ o, d (τ o) = 0 ∧ D (σ o) = 0) → (∀ o, δ' (τ' o) = 0 ∧ D (σ' o) = 0) →
          (∀ a, ∃ b, d (ψ a) = ψ b ∧ D (μ a) = μ b) → ∃ e : jacobian_criterion_structure Q, (∀ a, e (η a) = η (d a)) ∧ (∀ a, e (β a) = β (D a)) ∧ ∀ a, e (η' a) = δ' a := by
  obtain ⟨Q₁, _, η, β, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := pushout_existence_with_derivations pushout_derivation_lifting ψ μ τ σ
  obtain ⟨Q, _, θ, η', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := pushout_existence_with_derivations pushout_derivation_lifting (β.comp μ') ψ' (β ∘ σ') τ'
  refine ⟨Q, _, θ.comp η, θ.comp β, η', congrArg θ.comp a1, bound_iterated.symm, fun o => congrArg θ (a2 o), fun o => (k_leq_R_bound o).symm, ?_,
    fun ξ z index_map_2 c c' t t' => ?_, fun d D δ' l c' t t' c => ?_⟩
  · rw [← RingHom.map_range, ← RingHom.map_range, ← Subring.map_sup, a3, ← RingHom.range_eq_map, card_le_two_pow_T]
  · obtain ⟨ζ, rfl, rfl⟩ := a_le_t_minus_invR_times_J_with_Q _ ξ z c t
    obtain ⟨ζ, rfl, rfl⟩ := block_matrix_assembly _ ζ index_map_2 c'.symm fun o => (t' o).symm
    exact ⟨ζ, rfl, rfl, rfl⟩
  obtain ⟨e, u, v⟩ := ackermann_bound_by_A _ _ (derivation_precompose_is_derivation η d) (derivation_precompose_is_derivation β D) (fun a => let ⟨b, x, y⟩ := c a
    (congrArg η x).trans ((RingHom.congr_fun a1 b).trans (congrArg β y).symm)) fun o => by simp [to_lex_ordering, t o]
  obtain ⟨e', u', v'⟩ := le_two_pow_T _ δ' (derivation_precompose_is_derivation θ e) l (fun a => (congrArg θ (v _)).trans (c' a).symm) fun o => by simp [to_lex_ordering, v, t' o]
  exact ⟨e', fun a => (u' _).trans (congrArg θ (u a)), fun a => (u' _).trans (congrArg θ (v a)), v'⟩
theorem integral_over_subfield {F : Type} [Field F] {t : Fin n → R} (h : good_homomorphism_data t) (w : R →+* F) (k : Subfield F) (m : ∀ i, w (t i) ∈ k) (r : R) :
    IsIntegral k (w r) := by
  obtain ⟨Q, _, η, η', -, -, e, -, u, -⟩ := pushout_derivation_lifting _ k R (eval₂Hom (Int.castRingHom k) fun i => ⟨_, m i⟩) (eval₂Hom (Int.castRingHom R) t)
  obtain ⟨ζ, a, rfl⟩ := u F k.subtype w (ringHom_ext' (RingHom.ext_int _ _) fun i => by simp)
  obtain ⟨P, b, c⟩ := etale_implies_integral (e h) (η' r)
  exact ⟨P, b, by rw [show algebraMap k F = _ from a.symm, RingHom.comp_apply, ← Polynomial.hom_eval₂, c, map_zero]⟩
end

variable {P : subspace_data_structure A N n} {P' : subspace_data_structure A' N n} {φ : A →+* B} {φ' : A' →+* B} {D : Fin n → jacobian_criterion_structure B} {c : sq_matrix N B}
theorem ad_map_ring_hom_derivation_integral_extension (β : B →+* R) (x : vec_2 N B) : (P.ad φ x).map β = P.ad (β.comp φ) (β ∘ x) := linear_combination_commutes_with_ring_map_evaluation_lift_propagation β _ x
theorem map_expansion_x (β : B →+* R) (d : jacobian_criterion_structure B) : (P.derivation_image φ d).map β = ∑ j, β (d (φ (P.t j))) • (P.Γ j).map (β.comp φ) := by
  ext a b; simp [subspace_data_structure.derivation_image, Matrix.sum_apply]
theorem localization_x {pr : ι → B →+* R} (inj : ∀ b, (∀ i, pr i b = 0) → b = 0) {D' : Fin n → jacobian_criterion_structure R} (h : ∀ i l b, pr i (D l b) = D' l (pr i b))
    (u : IsUnit c) (m : ∀ i, P.equivalence_conditions ((pr i).comp φ) P' ((pr i).comp φ') D' (c.map (pr i))) : P.equivalence_conditions φ P' φ' D c := by
  have e : ∀ {a b : B}, (∀ i, pr i a = pr i b) → a = b := fun k => sub_eq_zero.1 (inj _ fun i => by rw [map_sub, k, sub_self])
  have e' : ∀ {κ κ' : Type} {a b : Matrix κ κ' B}, (∀ i, a.map (pr i) = b.map (pr i)) → a = b := fun k =>
    Matrix.ext fun a b => e fun i => congrFun₂ (k i) a b
  refine ⟨fun l => ⟨fun a => e fun i => (h i l _).trans (((m i).ext l).1 a), fun a => e fun i => ?_⟩, ⟨u, fun x => e' fun i => ?_⟩,
    funext fun a => e fun i => congrFun (f := pr i ∘ _) (g := pr i ∘ _) ?_ a, fun l => e' fun i => ?_, e' fun i => ?_⟩
  · simpa only [map_sum, map_mul, h, RingHom.comp_apply] using ((m i).ext l).2 a
  · rw [Matrix.map_mul, Matrix.map_mul, ad_map_ring_hom_derivation_integral_extension, ad_map_ring_hom_derivation_integral_extension, ring_hom_map_matVec_mul]; exact (m i).lie.2 _
  · have : pr i ∘ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c.map (pr i) *ᵥ ((pr i).comp φ ∘ P.h) - (pr i).comp φ' ∘ P'.h :=
      funext fun a => (map_sub _ _ _).trans (congrArg (· - _) (congrFun (ring_hom_map_matVec_mul _ _ _) a))
    rw [ring_hom_map_matVec_mul, ad_map_ring_hom_derivation_integral_extension, this]; exact (m i).to_module_map
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_expansion_x]
    simp only [h]
    exact (congrArg (· + _) (Matrix.ext fun a b => h i l _)).trans ((m i).flat l)
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact (m i).jac.trans (congrArg (· * _) (Matrix.ext fun a b => (h i b _).symm))
theorem subring_membership_from (ok : P.base_change_data) (u : IsUnit (2 : A)) (m : P.equivalence_conditions φ P' φ' D c) {T : Subring B} (h : ∀ a, φ a ∈ T) (h' : ∀ a, φ' a ∈ T)
    (k : ∀ a b, c a b ∈ T) (l : Fin n) : (∀ b, D l (φ' (P'.t b)) ∈ T) ∧ ∀ a b, D l (c a b) ∈ T := by
  obtain ⟨r, e⟩ := Box_g6_eval.height_inv_le ok u
  have j : ∀ b, D l (φ' (P'.t b)) ∈ T := fun b => by
    have := matrix_mul_entries_in_subring_derivation_integral_extension (matrix_mul_entries_in_subring_derivation_integral_extension (c := P'.l.map φ') (fun _ _ => h' _) k) (c' := r.map φ) (fun _ _ => h _) b l
    rwa [m.jac, Matrix.mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at this
  refine ⟨j, fun a b => (congrArg (· ∈ T) (congrFun₂ (eq_sub_of_add_eq (m.flat l)) a b)).mpr <| sub_mem (matrix_mul_entries_in_subring_derivation_integral_extension (fun a b => ?_) k a b)
    (matrix_mul_entries_in_subring_derivation_integral_extension k (fun _ _ => h _) a b)⟩
  rw [subspace_data_structure.derivation_image, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (j i) (h' _)
theorem linear_combination_derivation_integral_extension {s : CoefficientData} [Fintype ι] {P : subspace_data_structure A s.N n} {g : sq_matrix s.N B} {d : ι → jacobian_criterion_structure B} {a : ι → vec_2 s.N B} (h : ∀ l, differential_matrix_data P φ g (d l) (a l))
    {η : B →+* Q} {δ : jacobian_criterion_structure Q} {c : ι → Q} (k : ∀ f, δ (η f) = ∑ l, c l * η (d l f)) :
    differential_matrix_data P (η.comp φ) (g.map η) δ (∑ l, c l • fun r => η (a l r)) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [RingHom.comp_apply, k, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [(h l).1 x]; simp only [map_sum, map_mul, Finset.mul_sum, mul_assoc]
  have e : P.derivation_image (η.comp φ) δ = ∑ l, c l • (P.derivation_image φ (d l)).map η := by
    simp only [map_expansion_x, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [subspace_data_structure.derivation_image, RingHom.comp_apply, k, Finset.sum_smul]
  rw [e, show (g.map η).map δ = ∑ l, c l • (g.map (d l)).map η from Matrix.ext fun i j => by simp [k, Matrix.sum_apply], L.ad_finset_sum,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add η), (h l).2, Matrix.map_mul, map_ad_map]
  rfl
theorem transfer_residue_etale_existence {s : CoefficientData} (h : submodule_extension_structure s A) (φ : A →+* B) : submodule_extension_structure s B := ⟨map_ofNat φ 2 ▸ h.1.map φ, by
  rw [show transpose_relation s.L B = φ.mapMatrix (transpose_relation s.L A) from Matrix.ext fun _ _ => (map_intCast φ _).symm, ← φ.map_det]; exact h.2.map φ⟩
theorem unit_map_inv_eq_inv_map_derivation_integral_extension (u : IsUnit c) (β : B →+* R) : c⁻¹.map β = (c.map β)⁻¹ := (inv_eq_left_inv (by
  rw [← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det c).1 u), Matrix.map_one _ (map_zero β) (map_one β)])).symm
theorem mat_inv_preserves_representation {m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) ℂ, E * X = 1 :=
  mulVec_surjective_iff_exists_right_inverse.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (Module.finrank_fin_fun ℂ).symm)))
theorem scalar_map_transfer_property {s : CoefficientData} {T : Subring Q} {c : sq_matrix s.N T} {c' : sq_matrix s.N Q} {q : ℕ} (e : c.map T.subtype = (q : Q) • c') :
    (strict_weight_vanishing c' → commutation_scaling_condition s 1 c' → strict_weight_vanishing c ∧ commutation_scaling_condition s (q : T) c) ∧ ∀ (d : jacobian_criterion_structure T) (d' : jacobian_criterion_structure Q) a a', (∀ b, (d b).1 = d' b) →
      c'.map d' + c' * ad s.L Q (T.subtype ∘ a) = ad s.L Q (T.subtype ∘ a') * c' → c.map d + c * ad s.L T a = ad s.L T a' * c := by
  refine ⟨fun f l => ⟨fun a b h => Subtype.ext ((congrFun₂ e a b).trans (by rw [Matrix.smul_apply, f a b h, smul_zero]; rfl)),
    fun x => Matrix.map_injective T.subtype_injective ?_⟩, fun d d' a a' h k => Matrix.map_injective T.subtype_injective ?_⟩ <;> beta_reduce
  · rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, map_ad_map, map_ad_map, ring_hom_map_matVec_mul, e, map_natCast, smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← l, one_smul]
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_ad_map, map_ad_map, e, smul_mul_assoc, mul_smul_comm, ← k, smul_add]
  exact congrArg (· + _) (Matrix.ext fun i j => (h _).trans ((congrArg d' (congrFun₂ e i j)).trans (by simp)))

end almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_integral_extension
