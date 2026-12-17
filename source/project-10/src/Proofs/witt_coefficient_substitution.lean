module
public import Proofs.auxiliary_data_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core

section Evaluation
variable {γ ι : Type}

private theorem eval_commutes_ring_hom {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (mv_eval_with_integer_and_ring_vars c x P) = mv_eval_with_integer_and_ring_vars c (k ∘ x) P := by
  simp only [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

private theorem poly_eval_commutes_ring_hom {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (eval_mod_p c x Θ a) = eval_mod_p c (k ∘ x) (k Θ) a := by
  simp only [eval_mod_p]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => eval_commutes_ring_hom k c x P

theorem aeval_X_eq_witt_coefficient_bounds {S : Type} [CommRing S] (c : γ → ℤ) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) P) = mv_eval_with_integer_and_ring_vars c y P := by
  have h := eval_commutes_ring_hom (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom c X P
  have e : ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom ∘ X) = y := funext fun i => aeval_X y i
  rw [e] at h
  exact h

theorem pderiv_X_eq_pderiv (c : γ → ℤ) (o : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv o (mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) P) = mv_eval_with_integer_and_ring_vars c X (pderiv (Sum.inr o) P) := by
  classical
  have hX : ∀ v : γ ⊕ ι, pderiv o (mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) (X v)) = mv_eval_with_integer_and_ring_vars c X (pderiv (Sum.inr o) (X v)) := by
    intro v
    cases v with
    | inl g => simp [mv_eval_with_integer_and_ring_vars, pderiv_X, Pi.single_apply]
    | inr i =>
      by_cases h : i = o
      · subst h; simp [mv_eval_with_integer_and_ring_vars, pderiv_X]
      · simp [mv_eval_with_integer_and_ring_vars, pderiv_X, Pi.single_apply, h]
  induction P using MvPolynomial.induction_on with
  | C a => simp [mv_eval_with_integer_and_ring_vars, pderiv_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hP, hX]

theorem totalDegree_le_2 (c : γ → ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) P).totalDegree ≤ P.totalDegree := by
  classical
  have hg : ∀ v : γ ⊕ ι, (Sum.elim (fun g => ((c g : ℤ) : MvPolynomial ι ℤ)) X v).totalDegree ≤ 1 := by
    intro v
    cases v with
    | inl g => rw [Sum.elim_inl, ← eq_intCast C (c g), totalDegree_C]; exact zero_le_one
    | inr i => rw [Sum.elim_inr, totalDegree_X]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom, eval₂_monomial,
    show (Int.castRingHom (MvPolynomial ι ℤ)) (P.coeff m) = C (P.coeff m) from
      (eq_intCast _ _).trans (eq_intCast C _).symm]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m v) (hg v))

end Evaluation

section Construction
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (c : γ → ℤ)

abbrev dl_image : MvPolynomial (Fin s) ℤ := mv_eval_with_integer_and_ring_vars c X 𝓜.dl

abbrev adjoin_root_type_witt_coefficient_bounds : Type :=
  AdjoinRoot (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (dl_image 𝓜 c))).comp (mv_eval_with_integer_and_ring_vars c X)))

def root_map_X (i : Fin s) : adjoin_root_type_witt_coefficient_bounds 𝓜 c :=
  AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (dl_image 𝓜 c)) (X i))

def root_map_phi (f : Φ) : adjoin_root_type_witt_coefficient_bounds 𝓜 c :=
  AdjoinRoot.of _ (IsLocalization.Away.invSelf (dl_image 𝓜 c)) * eval_mod_p c (root_map_X 𝓜 c) (AdjoinRoot.root _) (𝓜.el f)

theorem eq_adjoin_root_of (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mv_eval_with_integer_and_ring_vars c (root_map_X 𝓜 c) P =
      AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (dl_image 𝓜 c)) (mv_eval_with_integer_and_ring_vars c X P)) :=
  (eval_commutes_ring_hom ((AdjoinRoot.of _).comp (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (dl_image 𝓜 c)))) c X P).symm

theorem W_vanishes_at_root : eval_mod_p c (root_map_X 𝓜 c) (AdjoinRoot.root _) 𝓜.W = 0 := by
  have e : mv_eval_with_integer_and_ring_vars c (root_map_X 𝓜 c) = (AdjoinRoot.of _).comp
      ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (dl_image 𝓜 c))).comp (mv_eval_with_integer_and_ring_vars c X)) :=
    RingHom.ext fun P => eq_adjoin_root_of 𝓜 c P
  rw [eval_mod_p, e, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem dl_image_is_unit : IsUnit (mv_eval_with_integer_and_ring_vars c (root_map_X 𝓜 c) 𝓜.dl) := by
  rw [eq_adjoin_root_of]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

theorem eval_mul_root_identity (f : Φ) :
    mv_eval_with_integer_and_ring_vars c (root_map_X 𝓜 c) 𝓜.dl * root_map_phi 𝓜 c f = eval_mod_p c (root_map_X 𝓜 c) (AdjoinRoot.root _) (𝓜.el f) := by
  rw [eq_adjoin_root_of, root_map_phi, ← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_mul]

def degree_bound_witt_coefficient_bounds [Fintype Φ] [Fintype B] : ℕ :=
  1 + Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
      (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)

theorem root_power_expansion_witt_coefficient_bounds (hW : 𝓜.W.Monic) (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    mv_eval_with_integer_and_ring_vars c (root_map_X 𝓜 c) 𝓜.dl * root_map_phi 𝓜 c x * AdjoinRoot.root _ ^ (a : ℕ) =
      ∑ b : Fin (𝓜.W.natDegree + 1), mv_eval_with_integer_and_ring_vars c (root_map_X 𝓜 c) (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)) *
        AdjoinRoot.root _ ^ (b : ℕ) := by
  rw [eval_mul_root_identity]
  have hr := Polynomial.modByMonic_add_div (𝓜.el x * Polynomial.X ^ (a : ℕ)) 𝓜.W
  have h1 : eval_mod_p c (root_map_X 𝓜 c) (AdjoinRoot.root _) (𝓜.el x) * AdjoinRoot.root _ ^ (a : ℕ) =
      eval_mod_p c (root_map_X 𝓜 c) (AdjoinRoot.root _) ((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W) := by
    have e := congrArg (eval_mod_p c (root_map_X 𝓜 c) (AdjoinRoot.root _)) hr
    have h_w_nonneg : Polynomial.eval₂ (mv_eval_with_integer_and_ring_vars c (root_map_X 𝓜 c)) (AdjoinRoot.root _) 𝓜.W = 0 := W_vanishes_at_root 𝓜 c
    simp only [eval_mod_p, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, h_w_nonneg, zero_mul,
      add_zero] at e ⊢
    exact e.symm
  rw [h1, eval_mod_p, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hW)), ← Fin.sum_univ_eq_sum_range]

theorem comm_ring_inverse_swap {A : Type} [CommRing A] (inv_swap φp a a' b b' w u u' : A) (hph : inv_swap * a * u' = -(φp * b * u))
    (ha : a * a' = 1) (hb : b * b' = 1) : inv_swap * (b' * w) * u' = -(φp * (a' * w) * u) := by
  linear_combination (a' * b' * w) * hph - (inv_swap * b' * w * u') * ha - (φp * a' * w * u) * hb

end Construction

theorem main_result_placeholder_witt_coefficient_bounds : ring_extension_with_specialization := by
  intro γ Φ B _ _ _ s 𝓜
  classical
  refine ⟨degree_bound_witt_coefficient_bounds 𝓜, by unfold degree_bound_witt_coefficient_bounds; omega, fun c hc => ?_⟩
  obtain ⟨-, hinv, bounded_integral_power_and_root, h_root_bound, reduce_polynomial_identity_to_S⟩ := hc (adjoin_root_type_witt_coefficient_bounds 𝓜 c) (root_map_X 𝓜 c) (AdjoinRoot.root _) (root_map_phi 𝓜 c)
    (dl_image_is_unit 𝓜 c) (W_vanishes_at_root 𝓜 c) (eval_mul_root_identity 𝓜 c)
  have hT : (fun i => root_map_phi 𝓜 c (𝓜.fr 𝓜.root i)) = root_map_X 𝓜 c := funext bounded_integral_power_and_root
  have h_arg_root_map : ∀ β, 𝓜.arg (root_map_phi 𝓜 c) β =
      fun o : Option (Fin s) => root_map_phi 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < degree_bound_witt_coefficient_bounds 𝓜 := by
    unfold degree_bound_witt_coefficient_bounds; omega
  letI : Algebra ℤ (adjoin_root_type_witt_coefficient_bounds 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨adjoin_root_type_witt_coefficient_bounds 𝓜 c, inferInstance,
    { gen := root_map_phi 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      relfinrank_le_poly_degree := 𝓜.relfinrank_le_poly_degree
      adjoin_single_finite_dim_le_degree := 𝓜.adjoin_single_finite_dim_le_degree
      step := 𝓜.step
      P := fun β => mv_eval_with_integer_and_ring_vars c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (totalDegree_le_2 c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := reduce_polynomial_identity_to_S β hβ
        rw [h_arg_root_map] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [aeval_X_eq_witt_coefficient_bounds]; exact h1
        · rw [pderiv_X_eq_pderiv, aeval_X_eq_witt_coefficient_bounds]; exact h2
        · rw [pderiv_X_eq_pderiv, aeval_X_eq_witt_coefficient_bounds]; exact h3
      jac := fun β => root_map_phi 𝓜 c (𝓜.lattice_elem_from_scalars β) * ∏ i, root_map_phi 𝓜 c (𝓜.inv (𝓜.fr β i))
      root_product_eq_one := by
        show root_map_phi 𝓜 c (𝓜.lattice_elem_from_scalars 𝓜.root) * ∏ i, root_map_phi 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [h_root_bound, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← bounded_integral_power_and_root i]; exact (hinv _).1
      nonroot_product_relation := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := reduce_polynomial_identity_to_S β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), root_map_phi 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), root_map_phi 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show root_map_phi 𝓜 c (𝓜.lattice_elem_from_scalars β) * (∏ i, root_map_phi 𝓜 c (𝓜.inv (𝓜.fr β i))) * root_map_phi 𝓜 c (𝓜.u' β) =
          -(root_map_phi 𝓜 c (𝓜.lattice_elem_from_scalars (𝓜.par β)) * (∏ i, root_map_phi 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * root_map_phi 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => root_map_phi 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => root_map_phi 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact comm_ring_inverse_swap _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := dl_image 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      omega_zero_eq_one := by simp
      is_unit_and_deg := ⟨by rw [hT, aeval_X_eq_witt_coefficient_bounds]; exact dl_image_is_unit 𝓜 c,
        (totalDegree_le_2 c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => mv_eval_with_integer_and_ring_vars c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (totalDegree_le_2 c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [dl_image, aeval_X_eq_witt_coefficient_bounds]; exact root_power_expansion_witt_coefficient_bounds 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl h_w_nonneg => ?_⟩
  · show (root_map_phi 𝓜 c (𝓜.lattice_elem_from_scalars β) * ∏ i, root_map_phi 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, root_map_phi 𝓜 c (𝓜.fr β i) =
      root_map_phi 𝓜 c (𝓜.lattice_elem_from_scalars β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (mv_eval_with_integer_and_ring_vars c X P) = mv_eval_with_integer_and_ring_vars c T P := fun P =>
      (eval_commutes_ring_hom (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => mv_eval_with_integer_and_ring_vars c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (dl_image 𝓜 c)) := by
      rw [dl_image, hφ]; exact hdl
    obtain ⟨eval_alg_hom, hφ1⟩ : ∃ eval_alg_hom : Localization.Away (dl_image 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, eval_alg_hom (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (dl_image 𝓜 c)) (dl_image 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (dl_image 𝓜 c) hu P⟩
    have nonneg_product_5 : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (dl_image 𝓜 c))).comp
        (mv_eval_with_integer_and_ring_vars c X))).eval₂ eval_alg_hom Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show eval_alg_hom.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (dl_image 𝓜 c))).comp (mv_eval_with_integer_and_ring_vars c X)) =
          mv_eval_with_integer_and_ring_vars c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact h_w_nonneg
    obtain ⟨χ, hχ, h_last_cond⟩ : ∃ χ : adjoin_root_type_witt_coefficient_bounds 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = eval_alg_hom a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift eval_alg_hom Θ nonneg_product_5, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have h_rewrite_4 : χ ∘ root_map_X 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, root_map_X, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (root_map_phi 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [bounded_integral_power_and_root i]; exact congrFun h_rewrite_4 i
    · show mv_eval_with_integer_and_ring_vars c T 𝓜.dl * χ (root_map_phi 𝓜 c f) = eval_mod_p c T Θ (𝓜.el f)
      rw [← h_rewrite_4, ← h_last_cond, ← eval_commutes_ring_hom, ← poly_eval_commutes_ring_hom, ← map_mul, eval_mul_root_identity]

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
