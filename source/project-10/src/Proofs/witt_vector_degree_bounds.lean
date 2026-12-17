module
public import Proofs.witt_coefficient_substitution
public import Proofs.witt_vector_bit_bound
public import Proofs.bounded_model_framework

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_model_framework.diophantine_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.subalgebra_extension_existence

section Evaluation
variable {γ ι : Type}

theorem eval_commutes_ring_hom {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (mv_eval_with_integer_and_ring_vars c x P) = mv_eval_with_integer_and_ring_vars c (k ∘ x) P := by
  simp only [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

theorem poly_eval_commutes_ring_hom {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (eval_mod_p c x Θ a) = eval_mod_p c (k ∘ x) (k Θ) a := by
  simp only [eval_mod_p]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => eval_commutes_ring_hom k c x P

end Evaluation

theorem mod_by_monic_degree_bound_diophantine_degree_bounds {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic) {b : ℕ}
    (hb : ∀ k, (W.coeff k).totalDegree ≤ b) (n : ℕ) : ∀ (F : Polynomial (MvPolynomial σ ℤ)) (d : ℕ),
      (∀ k, n ≤ k → F.coeff k = 0) → (∀ k, (F.coeff k).totalDegree ≤ d) →
      ∀ k, ((F %ₘ W).coeff k).totalDegree ≤ d + n * b := by
  induction n with
  | zero =>
    intro F d hF _ k
    have zero : F = 0 := Polynomial.ext fun j => hF j (Nat.zero_le j)
    simp [zero]
  | succ n ih =>
    intro F d hF hd k
    by_cases hn : n < W.natDegree
    · rw [(Polynomial.modByMonic_eq_self_iff hW).2]
      · exact (hd k).trans (Nat.le_add_right _ _)
      · rw [Polynomial.degree_eq_natDegree hW.ne_zero]
        exact (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun j hj => hF j (by omega)
    have coeff : ∀ j, (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))).coeff j = F.coeff j -
        if n - W.natDegree ≤ j then W.coeff (j - (n - W.natDegree)) * F.coeff n else 0 := fun j => by
      rw [Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
    have over_rationals_type : F %ₘ W = (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))) %ₘ W := by
      rw [Polynomial.sub_modByMonic, Polynomial.self_mul_modByMonic hW, sub_zero]
    rw [over_rationals_type]
    refine (ih _ (d + b) (fun j hj => ?_) (fun j => ?_) k).trans (le_of_eq (by ring))
    · rw [coeff, if_pos (by omega)]
      rcases hj.eq_or_lt with rfl | hj
      · rw [show n - (n - W.natDegree) = W.natDegree by omega, hW.coeff_natDegree, one_mul, sub_self]
      · rw [hF j hj, Polynomial.coeff_eq_zero_of_natDegree_lt (p := W) (by omega), zero_mul, sub_zero]
    · rw [coeff]
      refine (totalDegree_sub _ _).trans (max_le ((hd j).trans (Nat.le_add_right _ _)) ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hb _) (hd n)).trans (add_comm b d).le)
      · simp

def degree_bound_formula_diophantine_degree_bounds_3 (b : ℕ) : ℕ := 1 + b + b + (b + (2 * b + 1) * b)

variable {γ Φ B : Type} [Fintype Φ] [Fintype B] {s : ℕ}

theorem complexity_bounded_by_degree_formula {𝓜 : auxiliary_structure_system_frame γ s Φ B} {b : ℕ} (h : model_bounded_at_level b 𝓜) :
    degree_bound_witt_coefficient_bounds 𝓜 ≤ degree_bound_formula_diophantine_degree_bounds_3 b := by
  obtain ⟨hdl, hW, slope_eq_lambda, -, hP⟩ := h
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Finset.sup_le fun β _ => (hP β).1) 1) hdl.1)
    (Finset.sup_le fun t _ => mod_by_monic_degree_bound_diophantine_degree_bounds 𝓜.monic.1 (fun k => (hW.2 k).1) _ _ _
      (fun k hk => ?_) (fun k => ?_) _)
  · have ha := t.2.1.2
    have hd := (slope_eq_lambda t.1).1
    have hρ := hW.1
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((slope_eq_lambda t.1).2 _).1
    · simp

theorem existence_of_solution_ring_with_lift (𝓜 : auxiliary_structure_system_frame γ s Φ B) {g : ℕ} (hg : degree_bound_witt_coefficient_bounds 𝓜 ≤ g) (c : γ → ℤ) (hc : 𝓜.representable c) :
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : jacobian_data_structure ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
      (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.jac_times_prod β = M.gen (𝓜.lattice_elem_from_scalars β)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
        (Θ : TruncatedWittVector p n S), IsUnit (mv_eval_with_integer_and_ring_vars c T 𝓜.dl) → eval_mod_p c T Θ 𝓜.W = 0 →
        ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
          ∀ f, mv_eval_with_integer_and_ring_vars c T 𝓜.dl * χ (M.gen f) = eval_mod_p c T Θ (𝓜.el f) := by
  classical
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

theorem hilbert_nullstellensatz_type_result (h_val_bound_9 : ∀ (p : ℕ) [Fact p.Prime], main_wit_existence_statement p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (𝓜 : auxiliary_structure_system_frame γ s Φ B) (hs : 0 < s)
    {g c' : ℕ} (hg : degree_bound_witt_coefficient_bounds 𝓜 ≤ g) (hc' : 1 ≤ c')
    (h_factorization_4 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c') {l A : ℕ}
    (𝒜 : auxiliary_data_type γ Φ B s A)
    (hA : auxiliary_data_valid 𝓜 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') (27 * g * s ^ 2 * (4 * c')) 𝒜) (κ : γ → ℤ)
    (hκ : 𝓜.representable κ) (p : ℕ) [Fact p.Prime] (hp : 2 * 2 ^ l ≤ p) (lt_max_right : A < p) :
    ∃ (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => 2 ^ l + 1)
      (R : index_tuple B s A → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
      Q₀ ≠ 0 ∧ Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        𝒜.monic_homogeneous_degree_condition κ p (2 ^ l + 1) f Q₀ (R f) := by
  obtain ⟨𝒜', _, M, hfr, bounded_integral_power_and_root, h_z_eval, hχ⟩ := existence_of_solution_ring_with_lift 𝓜 hg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, h_log_height_nonneg, h_aeval_bound, h_frobenius_twisted⟩ := h_val_bound_9 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    h_factorization_4
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : index_tuple B s A, ∃ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.monic_homogeneous_degree_condition κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.wit_polynomial_condition p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.index_tuple_exponent
        f.sqrt_expression_nr (f.index_tuple_weight_bound l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have eigenvalue_ratio : f.sqrt_expression_nr = 0 := by simp [index_tuple.sqrt_expression_nr, hk]
        by_cases he : f.index_tuple_exponent = 0
        · have hN : f.index_tuple_weight_bound l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [index_tuple.index_tuple_weight_bound, hk,      he]
          rw [eigenvalue_ratio, hN, zero_mul, he]
          exact (h_frobenius_twisted f.1).1
        · have hN : f.index_tuple_weight_bound l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.index_tuple_exponent i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [index_tuple.index_tuple_weight_bound, hk,      he]
          rw [eigenvalue_ratio, hN]
          refine (h_frobenius_twisted f.1).2.1 f.index_tuple_exponent ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast lt_max_right
          rw [abs_lt]
          simp only [index_tuple.index_tuple_exponent]
          constructor <;> linarith [hb.1,   hb.2]
      · have eigenvalue_ratio : f.sqrt_expression_nr = 1 := by simp [index_tuple.sqrt_expression_nr, hk]
        have hN : f.index_tuple_weight_bound l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [index_tuple.index_tuple_weight_bound, hk]
        rw [eigenvalue_ratio, hN]
        exact (h_frobenius_twisted f.1).2.2 f.index_tuple_exponent
    obtain ⟨R, h1, h2, h3⟩ := existence_of_witt_vector_solution_witt_coefficient_bounds 𝓜 𝒜 hA κ hκ p M hfr bounded_integral_power_and_root h_z_eval (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff pm_intertwining.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff pm_intertwining.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, h_log_height_nonneg, ?_, hR⟩
  refine mem_closed_sublevel_iff.2 fun e he => (mem_closed_sublevel_iff.1 h_aeval_bound e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith

end bounded_height_framework.height_bound_implications.bounded_model_framework.diophantine_degree_bounds
