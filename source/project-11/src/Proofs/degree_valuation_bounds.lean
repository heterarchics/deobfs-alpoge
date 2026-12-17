import Proofs.transcendental_derivation_data

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

section Degrees
variable {F : Type} [Field F]

private def degree_bounded_by_height_bound_transcendence (x : analytic_growth_bounds F) (d : ℤ) : Prop := ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma degree_bounded_zero (d : ℤ) : degree_bounded_by_height_bound_transcendence (0 : analytic_growth_bounds F) d := by simp [degree_bounded_by_height_bound_transcendence]

private lemma degree_bounded_by_height_bound_transcendence.mono {x : analytic_growth_bounds F} {d e : ℤ} (h : degree_bounded_by_height_bound_transcendence x d) (hde : d ≤ e) : degree_bounded_by_height_bound_transcendence x e :=
  fun m hm => (h m hm).trans hde

private lemma degree_bounded_by_height_bound_transcendence.add {x y : analytic_growth_bounds F} {d : ℤ} (hx : degree_bounded_by_height_bound_transcendence x d) (hy : degree_bounded_by_height_bound_transcendence y d) : degree_bounded_by_height_bound_transcendence (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma degree_bounded_by_height_bound_transcendence.tag_negate {x : analytic_growth_bounds F} {d : ℤ} (hx : degree_bounded_by_height_bound_transcendence x d) : degree_bounded_by_height_bound_transcendence (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma valuation_sum_house_gauss_norm_bounds {ι : Type*} (s : Finset ι) (f : ι → analytic_growth_bounds F) {d : ℤ}
    (h : ∀ k ∈ s, degree_bounded_by_height_bound_transcendence (f k) d) :
    degree_bounded_by_height_bound_transcendence (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => degree_bounded_by_height_bound_transcendence x d) (fun _ _ hx hy => hx.add hy) (degree_bounded_zero d) h

private lemma degree_bounded_by_height_bound_transcendence.mul {x y : analytic_growth_bounds F} {d e : ℤ} (hx : degree_bounded_by_height_bound_transcendence x d) (hy : degree_bounded_by_height_bound_transcendence y e) :
    degree_bounded_by_height_bound_transcendence (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma degree_bounded_one : degree_bounded_by_height_bound_transcendence (1 : analytic_growth_bounds F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma degree_bounded_finset_prod {ι : Type*} (s : Finset ι) (f : ι → analytic_growth_bounds F) (d : ι → ℤ)
    (h : ∀ k ∈ s, degree_bounded_by_height_bound_transcendence (f k) (d k)) : degree_bounded_by_height_bound_transcendence (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_bounded_one
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma homogeneous_degree_bounded {x : analytic_growth_bounds F} {n : ℕ} (h : x.IsHomogeneous n) : degree_bounded_by_height_bound_transcendence x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma degree_bounded_implies_total_degree_le {x : analytic_growth_bounds F} {n : ℕ} (h : degree_bounded_by_height_bound_transcendence x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section section_block_2
variable {F : Type} [Field F] {n : ℕ}

private lemma degree_bounded_constant (c : F) : degree_bounded_by_height_bound_transcendence (MvPolynomial.C c : analytic_growth_bounds F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def matrix_degree_banded (a : ℕ) (w : ℤ) (E : Matrix (Fin n) (Fin n) (analytic_growth_bounds F)) : Prop :=
  ∀ i j : Fin n, degree_bounded_by_height_bound_transcendence (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma valuation_one_matrix (a : ℕ) : matrix_degree_banded a 0 (1 : Matrix (Fin n) (Fin n) (analytic_growth_bounds F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact degree_bounded_one.mono (le_of_eq (by ring))
  · exact degree_bounded_zero _

private lemma matrix_degree_banded.mul {a : ℕ} {w v : ℤ} {E E' : Matrix (Fin n) (Fin n) (analytic_growth_bounds F)} (hE : matrix_degree_banded a w E)
    (h_k_exists : matrix_degree_banded a v E') : matrix_degree_banded a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact valuation_sum_house_gauss_norm_bounds _ _ fun k _ => ((hE i k).mul (h_k_exists k j)).mono (le_of_eq (by ring))

private lemma matrix_degree_banded.pow {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (analytic_growth_bounds F)} (hE : matrix_degree_banded a w E)
    (k : ℕ) :
    matrix_degree_banded a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using valuation_one_matrix (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma matrix_degree_banded.smul {a : ℕ} {w v : ℤ} {c : analytic_growth_bounds F} {E : Matrix (Fin n) (Fin n) (analytic_growth_bounds F)}
    (hc : degree_bounded_by_height_bound_transcendence c v)
    (hE : matrix_degree_banded a w E) : matrix_degree_banded a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma valuation_matrix_sum_house_gauss_norm_bounds {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (analytic_growth_bounds F))
    {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, matrix_degree_banded a w (f k)) : matrix_degree_banded a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact valuation_sum_house_gauss_norm_bounds _ _ fun k hk => h k hk i j

private lemma valuation_aeval_matrix_house_gauss_norm_bounds {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (analytic_growth_bounds F)} (hE : matrix_degree_banded a a E)
    (H : (analytic_growth_bounds F)[X])
    (hH : ∀ k, degree_bounded_by_height_bound_transcendence (H.coeff k) (w - a * k)) : matrix_degree_banded a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine valuation_matrix_sum_house_gauss_norm_bounds _ _ fun k _ => ?_
  have := matrix_degree_banded.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma valuation_matrix_det_height_bound_transcendence {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (analytic_growth_bounds F)} (hE : matrix_degree_banded a w E) :
    degree_bounded_by_height_bound_transcendence E.det (n * w) := by
  rw [Matrix.det_apply]
  refine valuation_sum_house_gauss_norm_bounds _ _ fun σ _ => ?_
  have H_product_rule : degree_bounded_by_height_bound_transcendence (∏ i, E (σ i) i) (n * w) := by
    have := degree_bounded_finset_prod Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact H_product_rule.tag_negate

private def companion_matrix_house_gauss_norm_bounds {R : Type*} [CommRing R] (G : R[X]) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma left_mul_matrix_eq_companion_house_gauss_norm_bounds {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) =
        companion_matrix_house_gauss_norm_bounds G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
      (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma norm_eq_det_companion {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (companion_matrix_house_gauss_norm_bounds G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq,
      ← aeval_algHom_apply,
    left_mul_matrix_eq_companion_house_gauss_norm_bounds hG]
  rfl

end section_block_2

section Resultant
variable {F : Type} [Field F]

private lemma pow_mod_eq_sub {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]}
    (hG : G.Monic) :
    X ^ G.natDegree %ₘ G = X ^ G.natDegree - G := by
  have hX : (X ^ G.natDegree : R[X]).degree = G.degree := by
    rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
  have hlt := degree_sub_lt_left hX (monic_X_pow _).ne_zero
      (by rw [leadingCoeff_X_pow, hG.leadingCoeff])
  rw [hX] at hlt
  calc X ^ G.natDegree %ₘ G = (X ^ G.natDegree - G) %ₘ G := by
        rw [sub_modByMonic, modByMonic_self hG, sub_zero]
    _ = X ^ G.natDegree - G := (modByMonic_eq_self_iff hG).2 hlt

private lemma coeffs_homogeneous_implies_is_hom {G : (analytic_growth_bounds F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
        matrix_degree_banded a a (companion_matrix_house_gauss_norm_bounds G) := by
  intro i j
  simp only [companion_matrix_house_gauss_norm_bounds, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2
        (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact degree_bounded_one.mono (le_of_eq (by rw [e]; ring))
    · exact degree_bounded_zero _
  · have h_power_eq : (j : ℕ) + 1 = G.natDegree := by omega
    rw [h_power_eq, pow_mod_eq_sub hG, coeff_sub,             coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi),
        zero_sub]
    refine (homogeneous_degree_bounded (hom i hi.le)).tag_negate.mono     (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ)   = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ)     + 1 := by exact_mod_cast h_power_eq.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma total_degree_derivative_bound_house_gauss_norm_bounds {G : (analytic_growth_bounds F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (project_x G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, degree_bounded_by_height_bound_transcendence ((derivative G).coeff k)
      (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : analytic_growth_bounds F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((homogeneous_degree_bounded (hom (k + 1) hk)).mul (degree_bounded_constant _)).mono              (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ)     - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 :=    by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact degree_bounded_zero _
  have := valuation_matrix_det_height_bound_transcendence (valuation_aeval_matrix_house_gauss_norm_bounds (coeffs_homogeneous_implies_is_hom hG hom) _ hD)
  rw [project_x, norm_eq_det_companion hG]
  exact degree_bounded_implies_total_degree_le (by rw [Nat.cast_mul]; exact this)

private lemma norm_commutes_with_ring_hom_house_gauss_norm_bounds {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S
        (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [norm_eq_det_companion hG, norm_eq_det_companion (hG.map φ), RingHom.map_det]
  have total_coeff_degree : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr total_coeff_degree
  have preservation : φ.mapMatrix (companion_matrix_house_gauss_norm_bounds G) = Matrix.reindex e e (companion_matrix_house_gauss_norm_bounds (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, companion_matrix_house_gauss_norm_bounds,
      Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have is_unit_preserved_under_ring_map : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [is_unit_preserved_under_ring_map, preservation, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.det_reindex_self]

end Resultant

section step_function_structure_matrix_step_filtration_foundations
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

private lemma d_eval_partial_derivative (C : step_function_structure_matrix_step_filtration_foundations Ω) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (P : analytic_growth_bounds K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t] (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.d_t_eq_one]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul,
      map_add, map_mul, map_mul, hX]

private lemma d_chain_rule_univariate (C : step_function_structure_matrix_step_filtration_foundations Ω) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (s : Ω) (P : (analytic_growth_bounds K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]) s) =
      (monomial_weight 1 P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]) s +
        (derivative P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t])
            s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (monomial_weight 1 P).eval₂ ψ s = ∑ j ∈ P.support,
      ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [monomial_weight, eval₂_finsetSum, eval₂_monomial]
  have eval_rename_sum_inr_eq_aeval_map : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, d_eval_partial_derivative]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma nat_degree_eval_bound (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (P : analytic_growth_bounds K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X] P).natDegree ≤ P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, RingHom.coe_comp,
      Function.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

end step_function_structure_matrix_step_filtration_foundations

theorem multivariate_relation_bound_main : multivariate_relation_bound := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF height_one_spectrum_of_maximal hs hR
  have : FiniteDimensional algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ Ω := C.finite
  let alg_hom_2 : analytic_growth_bounds K →+* algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯).comp i) ![1, AdjoinSimple.gen algebraic_closure_Q_galois_stabilizer_arithmetic C.t]
  set ψ : analytic_growth_bounds K →+* Ω := MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t] with h_cod_restrict
  have hψ : (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ Ω).comp alg_hom_2 = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [alg_hom_2, ψ]
    · fin_cases n <;> simp [alg_hom_2, ψ]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : (analytic_growth_bounds K)[X], aeval s (P.map alg_hom_2) = P.eval₂ ψ s := fun P => by
    rw [aeval_def, eval₂_map, hψ]
  have htop : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact height_one_spectrum_of_maximal)
  have hsi : IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ s := .of_finite _ s
  have exists_orthogonal_nilpotent_element : G.map alg_hom_2 = minpoly algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map alg_hom_2)
      (minpoly.dvd _ s (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯[X], Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ (AdjoinRoot.mk (minpoly algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ s) p) =
      Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ s) ≃ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (analytic_growth_bounds K)[X], alg_hom_2 (project_x G H) = Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [project_x, norm_commutes_with_ring_hom_house_gauss_norm_bounds alg_hom_2 hF.monic, exists_orthogonal_nilpotent_element, hnorm, homogeneous_form_eval_diophantine_approximation_main_2]
  have hd := d_chain_rule_univariate C i s G
  rw [← h_cod_restrict, hs, map_zero] at hd
  have hf : (linear_combination_derivatives_root_height_bounds_3 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
      (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [linear_combination_derivatives_root_height_bounds_3, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow, map_zero, map_neg, map_one,
        zero_mul,
      zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [h_cod_restrict]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [h_cod_restrict]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← derivative_map, exists_orthogonal_nilpotent_element]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : alg_hom_2 (project_x G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ : alg_hom_2 (project_x G (linear_combination_derivatives_root_height_bounds_3 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
      alg_hom_2 (project_x G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : analytic_growth_bounds K →+* algebraic_closure_Q_galois_stabilizer_arithmetic[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((alg_hom_2 P : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ Ω).comp alg_hom_2 = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul
        (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K algebraic_closure_Q_galois_stabilizer_arithmetic := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosed.lift
    let tangent_ring_hom : analytic_growth_bounds (AlgebraicClosure K) →+* algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯).comp j.toRingHom) ![1, AdjoinSimple.gen algebraic_closure_Q_galois_stabilizer_arithmetic C.t]
    have hcomp : tangent_ring_hom.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = alg_hom_2 := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [tangent_ring_hom, alg_hom_2, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [tangent_ring_hom, alg_hom_2]
    have approx_comap_prop : (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic :=
        hF.monic.map _
    have hirr : Irreducible (G.map alg_hom_2) := exists_orthogonal_nilpotent_element ▸ minpoly.irreducible hsi
    have key : ∀ P : (analytic_growth_bounds (AlgebraicClosure K))[X], IsUnit P.leadingCoeff → IsUnit (P.map tangent_ring_hom) →
        IsUnit P := by
      intro P hu h_mu_bound_2
      have h0 : tangent_ring_hom P.leadingCoeff ≠ 0 := (hu.map tangent_ring_hom).ne_zero
      have hP := natDegree_eq_zero_of_isUnit h_mu_bound_2
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hPQ, approx_comap_prop.leadingCoeff]
      have is_unit_preserved_under_ring_map : G.map alg_hom_2 = P.map tangent_ring_hom * Q.map tangent_ring_hom := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit is_unit_preserved_under_ring_map with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h total_degree_homog h_assumption_2
    obtain ⟨k, hk⟩ := total_degree_homog
    obtain ⟨m, hm⟩ := h_assumption_2
    have delta_ne_zero_3 := hΔ
    rw [hk, map_mul] at delta_ne_zero_3
    have height_bound_with_discriminant_height_and_lattice_definitions : alg_hom_2 h ≠ 0 := left_ne_zero_of_mul delta_ne_zero_3
    have transition_matrix_existence : alg_hom_2 k ≠ 0 := right_ne_zero_of_mul delta_ne_zero_3
    have main_conjunction_third_group_holds : alg_hom_2 m = alg_hom_2 k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ height_bound_with_discriminant_height_and_lattice_definitions this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply transition_matrix_existence
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have h_divisibility_3 := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, main_conjunction_third_group_holds]; push_cast; ring)
    have total_coeff_degree : (ρ k).natDegree ≤ k.totalDegree := nat_degree_eval_bound i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have h_sum_bound_5 := total_degree_derivative_bound_house_gauss_norm_bounds hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => height_bound_with_discriminant_height_and_lattice_definitions (by rw [h0, map_zero]))
      (fun h0 => transition_matrix_existence (by rw [h0, map_zero])), hF.deg] at h_sum_bound_5
    have e : C.adjoin_finite_rank * (a * (C.adjoin_finite_rank - 1)) = a * C.adjoin_finite_rank * (C.adjoin_finite_rank - 1) := by ring
    omega

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
