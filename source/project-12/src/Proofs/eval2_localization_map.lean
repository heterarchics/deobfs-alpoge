module
public import Proofs.specialization_congruence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open MvPolynomial bounded_height_framework.V
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open bounded_height_framework.height_bound_implications.subalgebra_extension_existence (jacobian_data_structure)

namespace localization_adjoin_root

variable {γ Φ B : Type} {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)

def eval2_hom_sum_elim {ι : Type} : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι Λ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (c g)) X)

theorem eval2_commutes_with_hom {ι A : Type} [CommRing A] (f : Λ →+* A) (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq (f ∘ c) x φ = eval₂ f x (eval2_hom_sum_elim c φ) := by
  have h : ring_hom_from_pq (f ∘ c) x = (eval₂Hom f x).comp (eval2_hom_sum_elim c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((ring_hom_from_pq (f ∘ c) x).comp C)
        (((eval₂Hom f x).comp (eval2_hom_sum_elim c)).comp C)) r
    · rintro (g | i) <;> simp [ring_hom_from_pq, eval2_hom_sum_elim]
  exact RingHom.congr_fun h φ

theorem pderiv_commutes_with_map_localization_adjoin_root {ι : Type} (o : ι) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    eval2_hom_sum_elim c (pderiv (Sum.inr o) φ) = pderiv o (eval2_hom_sum_elim c φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp [eval2_hom_sum_elim, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : eval2_hom_sum_elim c (pderiv (Sum.inr o) (X n)) = pderiv o (eval2_hom_sum_elim c (X n)) := by
      rcases n with g | j
      · simp [eval2_hom_sum_elim, pderiv_X, Pi.single_apply]
      · by_cases h : j = o
        · subst h; simp [eval2_hom_sum_elim, pderiv_X]
        · simp [eval2_hom_sum_elim, pderiv_X, Pi.single_apply, h]
    simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem total_degree_nonincreasing {ι : Type} (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    (eval2_hom_sum_elim c φ).totalDegree ≤ φ.totalDegree := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have hC : (eval2_hom_sum_elim c (C (φ.coeff d) : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree = 0 := by
    rw [eval2_hom_sum_elim, coe_eval₂Hom, eval₂_C, eq_intCast, ← map_intCast (C : Λ →+* MvPolynomial ι Λ), totalDegree_C]
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have hX : (eval2_hom_sum_elim c (X i : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ 1 := by
    rcases i with g | j
    · simp [eval2_hom_sum_elim]
    · simpa [eval2_hom_sum_elim, X] using totalDegree_monomial_le (Finsupp.single j 1) (1 : Λ)
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ hX
    _ = d i := mul_one _

theorem ideal_specialization_preserved_under_ring_hom {A : Type} [CommRing A] (k : Λ →+* A) {I : Ideal (MvPolynomial γ ℤ)}
    (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I (k ∘ c) := by
  intro g hg
  have h : aeval (k ∘ c) g = k (aeval c g) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [h, hc g hg, map_zero]

variable (𝓜 : auxiliary_structure_system_frame γ s Φ B)

def den : MvPolynomial (Fin s) Λ := eval2_hom_sum_elim c 𝓜.dl

abbrev Loc : Type := Localization.Away (den c 𝓜)

def mv_to_loc : MvPolynomial (γ ⊕ Fin s) ℤ →+* Loc c 𝓜 := (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜)).comp (eval2_hom_sum_elim c)

def mapped_polynomial_localization_adjoin_root : Polynomial (Loc c 𝓜) := 𝓜.W.map (mv_to_loc c 𝓜)

abbrev adjoin_root_type_localization_adjoin_root : Type := AdjoinRoot (mapped_polynomial_localization_adjoin_root c 𝓜)

def mv_to_adjoin : MvPolynomial (γ ⊕ Fin s) ℤ →+* adjoin_root_type_localization_adjoin_root c 𝓜 := (AdjoinRoot.of _).comp (mv_to_loc c 𝓜)

def vars_in_adjoin (i : Fin s) : adjoin_root_type_localization_adjoin_root c 𝓜 := AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (X i))

def root_element : adjoin_root_type_localization_adjoin_root c 𝓜 := AdjoinRoot.root _

theorem dl_is_unit : IsUnit (mv_to_adjoin c 𝓜 𝓜.dl) :=
  (IsLocalization.Away.algebraMap_isUnit (den c 𝓜)).map (AdjoinRoot.of _)

def dl_inverse : adjoin_root_type_localization_adjoin_root c 𝓜 := ↑(dl_is_unit c 𝓜).unit⁻¹

def gen (f : Φ) : adjoin_root_type_localization_adjoin_root c 𝓜 := dl_inverse c 𝓜 * (𝓜.el f).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜)

theorem algebra_map_compat_localization_adjoin_root (a : Λ) :
    algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) a = AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply Λ (MvPolynomial (Fin s) Λ) (Loc c 𝓜), MvPolynomial.algebraMap_eq]

theorem eval_compat : ring_hom_from_pq (algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) ∘ c) (vars_in_adjoin c 𝓜) = mv_to_adjoin c 𝓜 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_int ((ring_hom_from_pq (algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) ∘ c) (vars_in_adjoin c 𝓜)).comp C)
      ((mv_to_adjoin c 𝓜).comp C)) r
  · rintro (g | i)
    · simp [ring_hom_from_pq, mv_to_adjoin, mv_to_loc, eval2_hom_sum_elim, algebra_map_compat_localization_adjoin_root]
    · simp [ring_hom_from_pq, mv_to_adjoin, mv_to_loc, eval2_hom_sum_elim, vars_in_adjoin]

theorem aeval_eq_eval_localization_adjoin_root {ι A : Type} [CommRing A] [Algebra Λ A] (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (eval2_hom_sum_elim c φ) = ring_hom_from_pq (algebraMap Λ A ∘ c) x φ := by
  rw [aeval_def, eval2_commutes_with_hom]

theorem aeval_at_vars_eq_mv (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (vars_in_adjoin c 𝓜) (eval2_hom_sum_elim c φ) = mv_to_adjoin c 𝓜 φ := by
  rw [aeval_eq_eval_localization_adjoin_root, eval_compat]

theorem root_is_root : 𝓜.W.eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜) = 0 := by
  rw [mv_to_adjoin, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem dl_gen_mul (f : Φ) :
    mv_to_adjoin c 𝓜 𝓜.dl * gen c 𝓜 f = (𝓜.el f).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜) := by
  rw [gen, dl_inverse, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem main_gen_properties {I : Ideal (MvPolynomial γ ℤ)} (h_impl_prop : implicit_function_property 𝓜 I) (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) :
    IsUnit (poly_eval_via_split_hom (algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) ∘ c) (vars_in_adjoin c 𝓜) (root_element c 𝓜) (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, gen c 𝓜 f * gen c 𝓜 (𝓜.inv f) = 1) ∧ (∀ i, gen c 𝓜 (𝓜.fr 𝓜.root i) = vars_in_adjoin c 𝓜 i) ∧
    gen c 𝓜 (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, vars_in_adjoin c 𝓜 i ∧
    ∀ β ≠ 𝓜.root, ring_hom_from_pq (algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (𝓜.P β) = 0 ∧
      gen c 𝓜 (𝓜.u β) *
        ring_hom_from_pq (algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * ring_hom_from_pq (algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β)
        (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.lattice_elem_from_scalars β) * gen c 𝓜 (𝓜.fr (𝓜.par β) (𝓜.pos β)) * gen c 𝓜 (𝓜.u' β) =
        -(gen c 𝓜 (𝓜.lattice_elem_from_scalars (𝓜.par β)) * gen c 𝓜 (𝓜.fr β (𝓜.pos β)) * gen c 𝓜 (𝓜.u β)) :=
  h_impl_prop (adjoin_root_type_localization_adjoin_root c 𝓜) (algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) ∘ c) (vars_in_adjoin c 𝓜) (root_element c 𝓜) (gen c 𝓜)
    (ideal_specialization_preserved_under_ring_hom c _ hc) (by rw [eval_compat]; exact dl_is_unit c 𝓜)
    (by rw [poly_eval_via_split_hom, eval_compat]; exact root_is_root c 𝓜)
    (fun f => by rw [poly_eval_via_split_hom, eval_compat]; exact dl_gen_mul c 𝓜 f)

def reduced_power (f : Φ) (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  (𝓜.el f * Polynomial.X ^ a) %ₘ 𝓜.W

def degree_bound_localization_adjoin_root [Fintype Φ] [Fintype B] : ℕ :=
  (∑ β, (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((reduced_power 𝓜 f a).coeff b).totalDegree) + 1

theorem le_sum_of_terms {ι : Type} [Fintype ι] (h : ι → ℕ) (i : ι) : h i ≤ ∑ j, h j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem expand_reduced_power (f : Φ) (a : ℕ) :
    mv_to_adjoin c 𝓜 𝓜.dl * gen c 𝓜 f * root_element c 𝓜 ^ a = ∑ b : Fin (𝓜.W.natDegree + 1),
      mv_to_adjoin c 𝓜 ((reduced_power 𝓜 f a).coeff b) * root_element c 𝓜 ^ (b : ℕ) := by
  have hm := 𝓜.monic.1
  have key : (𝓜.el f * Polynomial.X ^ a).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜) =
      (reduced_power 𝓜 f a).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (𝓜.el f * Polynomial.X ^ a) 𝓜.W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, root_is_root, zero_mul, add_zero]
    rfl
  have h1 : (𝓜.el f).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜) * root_element c 𝓜 ^ a =
      (𝓜.el f * Polynomial.X ^ a).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have total_coeff_degree : (reduced_power 𝓜 f a).natDegree < 𝓜.W.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hm)
  rw [dl_gen_mul, h1, key, Polynomial.eval₂_eq_sum_range' (mv_to_adjoin c 𝓜) total_coeff_degree, Finset.sum_range]

section Fintype
variable [Fintype Φ] [Fintype B] {I : Ideal (MvPolynomial γ ℤ)} (h_impl_prop : implicit_function_property 𝓜 I) (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c)
include h_impl_prop hc

theorem root_product_eq_one : gen c 𝓜 (𝓜.lattice_elem_from_scalars 𝓜.root) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr 𝓜.root i)) = 1 := by
  obtain ⟨-, hinv, bounded_integral_power_and_root, hph, -⟩ := main_gen_properties c 𝓜 h_impl_prop hc
  rw [hph, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← bounded_integral_power_and_root i, hinv]

theorem nonroot_product_relation (β : B) (hβ : β ≠ 𝓜.root) :
    gen c 𝓜 (𝓜.lattice_elem_from_scalars β) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β) =
      -(gen c 𝓜 (𝓜.lattice_elem_from_scalars (𝓜.par β)) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i))) * gen c 𝓜 (𝓜.u β)) := by
  obtain ⟨-, hinv, -, -, hst⟩ := main_gen_properties c 𝓜 h_impl_prop hc
  obtain ⟨-, -, -, h⟩ := hst β hβ
  have e1 := (Finset.mul_prod_erase Finset.univ (fun i => gen c 𝓜 (𝓜.inv (𝓜.fr β i)))
    (Finset.mem_univ (𝓜.pos β))).symm
  have e2 : ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i)) = gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (𝓜.pos β))]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
  rw [e1, e2]
  linear_combination (gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * h -
    (gen c 𝓜 (𝓜.lattice_elem_from_scalars β) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β)) *
      hinv (𝓜.fr (𝓜.par β) (𝓜.pos β)) -
    (gen c 𝓜 (𝓜.lattice_elem_from_scalars (𝓜.par β)) * gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u β)) *
      hinv (𝓜.fr β (𝓜.pos β))

theorem aeval_gen_eq_eval (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (eval2_hom_sum_elim c φ) = mv_to_adjoin c 𝓜 φ := by
  have h : (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) = vars_in_adjoin c 𝓜 := funext (main_gen_properties c 𝓜 h_impl_prop hc).2.2.1
  rw [h, aeval_at_vars_eq_mv]

theorem rel (β : B) (hβ : β ≠ 𝓜.root) :
    aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (eval2_hom_sum_elim c (𝓜.P β)) = 0 ∧
      gen c 𝓜 (𝓜.u β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv none (eval2_hom_sum_elim c (𝓜.P β))) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv (some (𝓜.pos β)) (eval2_hom_sum_elim c (𝓜.P β))) = 1 := by
  have pair_fst_arg : (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β))) =
      𝓜.arg (gen c 𝓜) β := by
    funext o; cases o <;> rfl
  obtain ⟨h0, h1, h2, -⟩ := (main_gen_properties c 𝓜 h_impl_prop hc).2.2.2.2 β hβ
  rw [pair_fst_arg, ← pderiv_commutes_with_map_localization_adjoin_root, ← pderiv_commutes_with_map_localization_adjoin_root, aeval_eq_eval_localization_adjoin_root, aeval_eq_eval_localization_adjoin_root, aeval_eq_eval_localization_adjoin_root]
  exact ⟨h0, h1, h2⟩

theorem sign_type_from_embedding (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ degree_bound_localization_adjoin_root 𝓜) ∧
      aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * gen c 𝓜 x * root_element c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * root_element c 𝓜 ^ (b : ℕ) := by
  refine ⟨fun b => eval2_hom_sum_elim c ((reduced_power 𝓜 x a).coeff b), fun b => ?_, ?_⟩
  · have h1 := total_degree_nonincreasing c ((reduced_power 𝓜 x a).coeff b)
    have h2 : ((reduced_power 𝓜 x a).coeff b).totalDegree ≤ ∑ f, ∑ a : Fin (𝓜.W.natDegree + 1),
        ∑ b : Fin (𝓜.W.natDegree + 1), ((reduced_power 𝓜 f a).coeff b).totalDegree :=
      (le_sum_of_terms (fun b : Fin _ => ((reduced_power 𝓜 x a).coeff b).totalDegree) b).trans
        ((le_sum_of_terms (fun a : Fin _ => ∑ b : Fin _, ((reduced_power 𝓜 x a).coeff b).totalDegree) a).trans
          (le_sum_of_terms (fun f => ∑ a : Fin _, ∑ b : Fin _, ((reduced_power 𝓜 f a).coeff b).totalDegree) x))
    dsimp only
    unfold degree_bound_localization_adjoin_root
    omega
  · simp only [den, aeval_gen_eq_eval c 𝓜 h_impl_prop hc]
    exact expand_reduced_power c 𝓜 x a

def construct_structure_instance : jacobian_data_structure Λ (adjoin_root_type_localization_adjoin_root c 𝓜) s (degree_bound_localization_adjoin_root 𝓜) 𝓜.W.natDegree Φ B where
  gen := gen c 𝓜
  fr := 𝓜.fr
  fr' β i := 𝓜.inv (𝓜.fr β i)
  inv β i := (main_gen_properties c 𝓜 h_impl_prop hc).2.1 _
  root := 𝓜.root
  par := 𝓜.par
  rk := 𝓜.rk
  pos := 𝓜.pos
  relfinrank_le_poly_degree := 𝓜.relfinrank_le_poly_degree
  adjoin_single_finite_dim_le_degree := 𝓜.adjoin_single_finite_dim_le_degree
  step := 𝓜.step
  P β := eval2_hom_sum_elim c (𝓜.P β)
  u := 𝓜.u
  u' := 𝓜.u'
  deg β := by
    have h1 := total_degree_nonincreasing c (𝓜.P β)
    have h2 : (𝓜.P β).totalDegree ≤ ∑ β, (𝓜.P β).totalDegree := le_sum_of_terms (fun β => (𝓜.P β).totalDegree) β
    unfold degree_bound_localization_adjoin_root
    omega
  rel := rel c 𝓜 h_impl_prop hc
  jac β := gen c 𝓜 (𝓜.lattice_elem_from_scalars β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))
  root_product_eq_one := root_product_eq_one c 𝓜 h_impl_prop hc
  nonroot_product_relation := nonroot_product_relation c 𝓜 h_impl_prop hc
  δ := den c 𝓜
  ω a := root_element c 𝓜 ^ (a : ℕ)
  omega_zero_eq_one := pow_zero _
  is_unit_and_deg := by
    refine ⟨?_, ?_⟩
    · show IsUnit (aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (eval2_hom_sum_elim c 𝓜.dl))
      rw [aeval_gen_eq_eval c 𝓜 h_impl_prop hc]
      exact dl_is_unit c 𝓜
    · have := total_degree_nonincreasing c 𝓜.dl
      show (eval2_hom_sum_elim c 𝓜.dl).totalDegree ≤ degree_bound_localization_adjoin_root 𝓜
      unfold degree_bound_localization_adjoin_root
      omega
  table := sign_type_from_embedding c 𝓜 h_impl_prop hc

theorem main_conclusion_localization_adjoin_root : specialization_property_height_bound_assembly 𝓜 c (construct_structure_instance c 𝓜 h_impl_prop hc) := by
  obtain ⟨-, hinv, -⟩ := main_gen_properties c 𝓜 h_impl_prop hc
  refine ⟨rfl, rfl, fun β => ?_, ?_⟩
  · show (gen c 𝓜 (𝓜.lattice_elem_from_scalars β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * ∏ i, gen c 𝓜 (𝓜.fr β i) =
      gen c 𝓜 (𝓜.lattice_elem_from_scalars β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact hinv _), mul_one]
  · intro S _ τ T Θ v hu hW boolean_component_weight
    have h_embed_exists : ∀ φ, eval₂Hom τ T (eval2_hom_sum_elim c φ) = ring_hom_from_pq (τ ∘ c) T φ := fun φ => (eval2_commutes_with_hom c τ T φ).symm
    have hu0 : IsUnit (eval₂Hom τ T (den c 𝓜)) := by rw [den, h_embed_exists]; exact hu
    obtain ⟨h_ring_hom_2, complexification_tensor_lift, hL2⟩ : ∃ h_ring_hom_2 : Loc c 𝓜 →+* S, h_ring_hom_2.comp (mv_to_loc c 𝓜) = ring_hom_from_pq (τ ∘ c) T ∧
        ∀ a, h_ring_hom_2 (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) = τ a :=
      ⟨IsLocalization.Away.lift (den c 𝓜) hu0,
        RingHom.ext fun φ => by rw [RingHom.comp_apply, mv_to_loc, RingHom.comp_apply, IsLocalization.Away.lift_eq, h_embed_exists],
        fun a => by rw [IsLocalization.Away.lift_eq]; exact eval₂_C _ _ _⟩
    have hW' : (mapped_polynomial_localization_adjoin_root c 𝓜).eval₂ h_ring_hom_2 Θ = 0 := by
      rw [mapped_polynomial_localization_adjoin_root, Polynomial.eval₂_map, complexification_tensor_lift]
      exact hW
    obtain ⟨χ, chi_exists, hθ, halg⟩ : ∃ χ : adjoin_root_type_localization_adjoin_root c 𝓜 →+* S, χ.comp (mv_to_adjoin c 𝓜) = ring_hom_from_pq (τ ∘ c) T ∧
        χ (root_element c 𝓜) = Θ ∧ ∀ a, χ (algebraMap Λ (adjoin_root_type_localization_adjoin_root c 𝓜) a) = τ a :=
      ⟨AdjoinRoot.lift h_ring_hom_2 Θ hW',
        RingHom.ext fun φ => by rw [RingHom.comp_apply, mv_to_adjoin, RingHom.comp_apply, AdjoinRoot.lift_of, ← complexification_tensor_lift]; rfl,
        AdjoinRoot.lift_root hW',
        fun a => by rw [algebra_map_compat_localization_adjoin_root, AdjoinRoot.lift_of, hL2]⟩
    refine ⟨χ, halg, fun f => ?_⟩
    have h1 : χ (mv_to_adjoin c 𝓜 𝓜.dl) * χ (dl_inverse c 𝓜) = 1 := by
      rw [← map_mul, dl_inverse, IsUnit.mul_val_inv, map_one]
    have h2 : χ ((𝓜.el f).eval₂ (mv_to_adjoin c 𝓜) (root_element c 𝓜)) = ring_hom_from_pq (τ ∘ c) T 𝓜.dl * v f := by
      rw [Polynomial.hom_eval₂, hθ, chi_exists]
      exact (boolean_component_weight f).symm
    have h3 : χ (mv_to_adjoin c 𝓜 𝓜.dl) = ring_hom_from_pq (τ ∘ c) T 𝓜.dl := by rw [← chi_exists]; rfl
    show χ (gen c 𝓜 f) = v f
    rw [gen, map_mul, h2, ← h3, ← mul_assoc, mul_comm (χ (dl_inverse c 𝓜)), h1, one_mul]

end Fintype
end localization_adjoin_root

theorem existence_of_specializing_family_height_bound_assembly_3 : existence_of_specializing_family_height_bound_assembly_2 := by
  intro γ Φ B _ _ s 𝓜
  refine ⟨localization_adjoin_root.degree_bound_localization_adjoin_root 𝓜, 𝓜.W.natDegree, fun I h_impl_prop Λ _ c hc => ?_⟩
  exact ⟨localization_adjoin_root.adjoin_root_type_localization_adjoin_root c 𝓜, inferInstance, inferInstance, localization_adjoin_root.construct_structure_instance c 𝓜 h_impl_prop hc,
    localization_adjoin_root.main_conclusion_localization_adjoin_root c 𝓜 h_impl_prop hc⟩

end bounded_height_framework.V.height_bound_assembly
