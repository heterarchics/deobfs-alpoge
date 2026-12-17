module
public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Module IntermediateField Finset Polynomial

namespace adjoin_simple_basis_and_fiber

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)

theorem adjoin_simple_gen_injective : Function.Injective (aeval (R := k) (AdjoinSimple.gen k 𝓑.t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp 𝓑.transcendental
  have := congrArg (k⟮𝓑.t⟯).val hpq
  simpa [← aeval_algHom_apply] using this

theorem powers_of_gen_linear_independent (N : ℕ) :
    LinearIndependent k fun n : Fin N => (AdjoinSimple.gen k 𝓑.t) ^ (n : ℕ) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (aeval (AdjoinSimple.gen k 𝓑.t)).toLinearMap (LinearMap.ker_eq_bot.mpr adjoin_simple_gen_injective)
  have h' := h.comp (fun n : Fin N => (n : ℕ)) Fin.val_injective
  convert h' using 1
  ext n
  simp

theorem basis_powers_times_omega_linear_independent (N : ℕ) :
    LinearIndependent k fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2 := by
  have h := linearIndependent_smul (powers_of_gen_linear_independent (𝓑 := 𝓑) N) 𝓑.ω.linearIndependent
  convert h using 1
  ext q
  simp [Algebra.smul_def]

def y_image_of_t : Y.E := Y.y 𝓑.t

theorem kernel_coefficients_vanish (a : Fin (𝓑.m + 1) → P.L[X])
    (h : ∑ l, aeval (y_image_of_t Y) (a l) * Y.y (𝓑.ω l) = 0) (l : Fin (𝓑.m + 1)) : a l = 0 := by
  set N := (univ.sup fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l =>
    Nat.lt_succ_of_le (le_sup (f := fun l => (a l).natDegree) (mem_univ l))
  let v : Fin N × Fin (𝓑.m + 1) → K := fun q => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  have boolean_component_weight : LinearIndependent P.L (Y.y ∘ v) := by
    have h1 := Y.independent _ (v ∘ finProdFinEquiv.symm)
      ((basis_powers_times_omega_linear_independent N).comp _ finProdFinEquiv.symm.injective)
    have h2 := h1.comp _ finProdFinEquiv.injective
    convert h2 using 1
    ext q
    simp
  have hsum : ∑ q, (a q.2).coeff q.1 • (Y.y ∘ v) q = 0 := by
    rw [← h, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun n => (a l).coeff n • y_image_of_t Y ^ n * Y.y (𝓑.ω l)) N]
    refine sum_congr rfl fun n _ => ?_
    simp [v, y_image_of_t]
  ext n
  by_cases hn : n < N
  · simpa using Fintype.linearIndependent_iff.mp boolean_component_weight _ hsum (⟨n, hn⟩, l)
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN l) (not_lt.mp hn))]

def is_span_of_omega (f : Y.E) : Prop :=
  ∃ a : Fin (𝓑.m + 1) → P.L[X], f = ∑ l, aeval (y_image_of_t Y) (a l) * Y.y (𝓑.ω l)

variable {Y}

theorem is_span_of_omega.add {f g : Y.E} (hf : is_span_of_omega Y f) (hg : is_span_of_omega Y g) :
    is_span_of_omega Y (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by simp [add_mul, sum_add_distrib]⟩

theorem is_span_of_omega.is_span_of_omega_smul {f : Y.E} (hf : is_span_of_omega Y f) (h : P.L[X]) :
    is_span_of_omega Y (aeval (y_image_of_t Y) h * f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨fun l => h * a l, by simp [mul_sum, mul_assoc]⟩

theorem is_span_of_omega.finsum_x {α : Type} (s : Finset α) {f : α → Y.E} (hf : ∀ i ∈ s, is_span_of_omega Y (f i)) :
    is_span_of_omega Y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => is_span_of_omega.add) ⟨0, by simp⟩ hf

theorem omega_zero_maps_to_one : Y.y (𝓑.ω 0) = 1 := by
  rw [𝓑.omega_zero_eq_one]
  simp

theorem is_span_of_omega_of_aeval (h : P.L[X]) : is_span_of_omega Y (aeval (y_image_of_t Y) h) :=
  ⟨Pi.single 0 h, by simp [Pi.single_apply, apply_ite (aeval (y_image_of_t Y)), ite_mul, omega_zero_maps_to_one]⟩

theorem is_span_of_omega_omega (l : Fin (𝓑.m + 1)) : is_span_of_omega Y (Y.y (𝓑.ω l)) :=
  ⟨Pi.single l 1, by simp [Pi.single_apply]⟩

theorem y_aeval_t_eq_aeval_map (q : k[X]) : Y.y (aeval 𝓑.t q) = aeval (y_image_of_t Y) (q.map (algebraMap k P.L)) := by
  rw [aeval_map_algebraMap, ← aeval_algHom_apply]
  rfl

theorem omega_mul_expansion (l l' : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) * Y.y (𝓑.ω l') =
    ∑ a, aeval (y_image_of_t Y) ((𝓑.table l l' a).map (algebraMap k P.L)) * Y.y (𝓑.ω a) := by
  rw [← map_mul, 𝓑.mul_eq, map_sum]
  simp [y_aeval_t_eq_aeval_map]

theorem is_span_of_omega.mul {f g : Y.E} (hf : is_span_of_omega Y f) (hg : is_span_of_omega Y g) :
    is_span_of_omega Y (f * g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [sum_mul_sum]
  refine is_span_of_omega.finsum_x _ fun l _ => is_span_of_omega.finsum_x _ fun l' _ => ?_
  have : aeval (y_image_of_t Y) (a l) * Y.y (𝓑.ω l) * (aeval (y_image_of_t Y) (b l') * Y.y (𝓑.ω l')) =
      aeval (y_image_of_t Y) (a l * b l') * (Y.y (𝓑.ω l) * Y.y (𝓑.ω l')) := by
    rw [map_mul]; ring
  rw [this, omega_mul_expansion]
  exact (is_span_of_omega.finsum_x _ fun a _ => (is_span_of_omega_omega a).is_span_of_omega_smul _).is_span_of_omega_smul _

theorem pd_aeval_in_span (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) (h : P.L[X]) : ∃ h' : P.L[X], Y.pd j (aeval (y_image_of_t Y) h) = aeval (y_image_of_t Y) h' := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | monomial n c =>
    refine ⟨monomial n (P.pd j c), ?_⟩
    have hU : Y.pd j (y_image_of_t Y) = 0 := Y.pd_vanishes j _
    simp [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hU, Y.pd_commutes_algebra_map, mul_comm]

theorem is_span_of_omega.is_span_of_omega_pd {f : Y.E} (hf : is_span_of_omega Y f) (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) : is_span_of_omega Y (Y.pd j f) := by
  obtain ⟨a, rfl⟩ := hf
  rw [map_sum]
  refine is_span_of_omega.finsum_x _ fun l _ => ?_
  obtain ⟨h', hh'⟩ := pd_aeval_in_span (Y := Y) j (a l)
  rw [Derivation.leibniz, Y.pd_vanishes, smul_zero, zero_add, hh', smul_eq_mul, mul_comm]
  exact (is_span_of_omega_omega l).is_span_of_omega_smul _

variable (Y) in
def integral_element_subalgebra (e : ℕ) : Subalgebra P.L Y.E where
  carrier := {f | ∃ h : P.L[X], h.eval (e : P.L) ≠ 0 ∧ is_span_of_omega Y (aeval (y_image_of_t Y) h * f)}
  mul_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := hf.mul hg
    rwa [map_mul, mul_mul_mul_comm]
  add_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := (hf.is_span_of_omega_smul h').add (hg.is_span_of_omega_smul h)
    convert this using 1
    simp only [map_mul]
    ring
  algebraMap_mem' c := ⟨1, by simp, by simpa using is_span_of_omega_of_aeval (Y := Y) (C c)⟩

theorem is_span_of_omega.sub_2 {f g : Y.E} (hf : is_span_of_omega Y f) (hg : is_span_of_omega Y g) :
    is_span_of_omega Y (f - g) := by
  have := hf.add (hg.is_span_of_omega_smul (-1))
  simpa [sub_eq_add_neg] using this

theorem integral_element_mem_subalgebra {e : ℕ} {f : Y.E} (hf : is_span_of_omega Y f) : f ∈ integral_element_subalgebra Y e :=
  ⟨1, by simp, by simpa using hf⟩

theorem pd_mem_integral_subalgebra {e : ℕ} (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) {f : Y.E} (hf : f ∈ integral_element_subalgebra Y e) : Y.pd j f ∈ integral_element_subalgebra Y e := by
  obtain ⟨h, hh, hb⟩ := hf
  obtain ⟨h', hh'⟩ := pd_aeval_in_span (Y := Y) j h
  refine ⟨h * h, by simp [hh], ?_⟩
  have := ((hb.is_span_of_omega_pd j).is_span_of_omega_smul h).sub_2 (hb.is_span_of_omega_smul h')
  convert this using 1
  rw [Derivation.leibniz, hh', smul_eq_mul, smul_eq_mul, map_mul]
  ring

variable (Y) in
def gen_integral_element (e : ℕ) : integral_element_subalgebra Y e := ⟨y_image_of_t Y, integral_element_mem_subalgebra (by simpa using is_span_of_omega_of_aeval (Y := Y) X)⟩

variable (Y) in
def y_embedded_integral (e : ℕ) (l : Fin (𝓑.m + 1)) : integral_element_subalgebra Y e := ⟨Y.y (𝓑.ω l), integral_element_mem_subalgebra (is_span_of_omega_omega l)⟩

theorem aeval_coeq_modular_forms {e : ℕ} (q : P.L[X]) : ((aeval (gen_integral_element Y e) q : integral_element_subalgebra Y e) : Y.E) = aeval (y_image_of_t Y) q :=
  (aeval_algHom_apply (integral_element_subalgebra Y e).val (gen_integral_element Y e) q).symm.trans rfl

variable (Y) in
def kernel_ideal (e : ℕ) : Ideal (integral_element_subalgebra Y e) := Ideal.span {gen_integral_element Y e - (e : integral_element_subalgebra Y e)}

variable (Y) in
abbrev fiber_ring (e : ℕ) : Type := integral_element_subalgebra Y e ⧸ kernel_ideal Y e

variable (Y) in
def reduce (e : ℕ) : integral_element_subalgebra Y e →ₐ[P.L] fiber_ring Y e := Ideal.Quotient.mkₐ P.L (kernel_ideal Y e)

theorem reduce_gen_eq_e (e : ℕ) : reduce Y e (gen_integral_element Y e) = (e : fiber_ring Y e) := by
  have h : reduce Y e (gen_integral_element Y e - (e : integral_element_subalgebra Y e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact h

theorem reduce_aeval_eq_eval (e : ℕ) (q : P.L[X]) :
    reduce Y e (aeval (gen_integral_element Y e) q) = algebraMap P.L (fiber_ring Y e) (q.eval (e : P.L)) := by
  rw [← aeval_algHom_apply, reduce_gen_eq_e, ← map_natCast (algebraMap P.L (fiber_ring Y e)),
    aeval_algebraMap_apply, coe_aeval_eq_eval]

variable (Y) in
def fiber_y (e : ℕ) (l : Fin (𝓑.m + 1)) : fiber_ring Y e := reduce Y e (y_embedded_integral Y e l)

theorem reduce_expansion (e : ℕ) (x : integral_element_subalgebra Y e) (a : Fin (𝓑.m + 1) → P.L[X])
    (hx : (x : Y.E) = ∑ l, aeval (y_image_of_t Y) (a l) * Y.y (𝓑.ω l)) :
    reduce Y e x = ∑ l, (a l).eval (e : P.L) • fiber_y Y e l := by
  have : x = ∑ l, aeval (gen_integral_element Y e) (a l) * y_embedded_integral Y e l := by
    apply Subtype.ext
    simp [hx, aeval_coeq_modular_forms, y_embedded_integral]
  rw [this, map_sum]
  simp [reduce_aeval_eq_eval, fiber_y, Algebra.smul_def]

theorem fiber_y_spanning (e : ℕ) : ⊤ ≤ Submodule.span P.L (Set.range (fiber_y Y e)) := by
  rintro z -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨h, hh, a, ha⟩ := x.2
  have hr := reduce_expansion e (aeval (gen_integral_element Y e) h * x) a (by simpa [aeval_coeq_modular_forms] using ha)
  rw [map_mul, reduce_aeval_eq_eval, ← Algebra.smul_def] at hr
  have : Ideal.Quotient.mk _ x = reduce Y e x := rfl
  rw [this, ← inv_smul_smul₀ hh (reduce Y e x), hr]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

theorem fiber_y_linear_independent (e : ℕ) : LinearIndependent P.L (fiber_y Y e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hmem : (∑ l, c l • y_embedded_integral Y e l) ∈ kernel_ideal Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simpa [map_sum, map_smul, fiber_y] using hc
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨h, hh, a, ha⟩ := o.2
  have ho' : (o : Y.E) * (y_image_of_t Y - e) = ∑ l, c l • Y.y (𝓑.ω l) := by
    simpa [gen_integral_element, y_embedded_integral] using congrArg Subtype.val ho
  have hz := kernel_coefficients_vanish Y (fun l => h * C (c l) - (X - C (e : P.L)) * a l) (by
    calc _ = aeval (y_image_of_t Y) h * ((o : Y.E) * (y_image_of_t Y - e)) -
          (y_image_of_t Y - e) * (aeval (y_image_of_t Y) h * o) := by
            rw [ho', ha, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun l _ => ?_
            simp [Algebra.smul_def]
            ring
      _ = 0 := by ring) l
  have := congrArg (eval (e : P.L)) hz
  simpa [hh] using this

variable (Y) in
def def_basis_construction (e : ℕ) : Basis (Fin (𝓑.m + 1)) P.L (fiber_ring Y e) :=
  Basis.mk (fiber_y_linear_independent e) (fiber_y_spanning e)

variable (Y) in
def def_left_mul_matrix (e : ℕ) : integral_element_subalgebra Y e →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  (Algebra.leftMulMatrix (def_basis_construction Y e)).comp (reduce Y e)

theorem thm_basis_eq_family (e : ℕ) (l : Fin (𝓑.m + 1)) : def_basis_construction Y e l = fiber_y Y e l :=
  Basis.mk_apply _ _ _

theorem thm_repr_linear_comb (e : ℕ) (c : Fin (𝓑.m + 1) → P.L) (a : Fin (𝓑.m + 1)) :
    (def_basis_construction Y e).repr (∑ i, c i • fiber_y Y e i) a = c a := by
  simp_rw [← thm_basis_eq_family]
  rw [Basis.repr_sum_self]

theorem thm_matrix_entry_formula (e : ℕ) (f : integral_element_subalgebra Y e) (a b : Fin (𝓑.m + 1)) :
    def_left_mul_matrix Y e f a b = (def_basis_construction Y e).repr (reduce Y e (f * y_embedded_integral Y e b)) a := by
  simp [def_left_mul_matrix, Algebra.leftMulMatrix_eq_repr_mul, thm_basis_eq_family, fiber_y]

theorem thm_pd_smul_basis (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) (c : P.L) (i : Fin (𝓑.m + 1)) :
    Y.pd j (c • Y.y (𝓑.ω i)) = P.pd j c • Y.y (𝓑.ω i) := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.pd_vanishes, Y.pd_commutes_algebra_map]
  simp [Algebra.smul_def, mul_comm]

theorem thm_reduce_pd_commute (e : ℕ) (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) (x : integral_element_subalgebra Y e) (c : Fin (𝓑.m + 1) → P.L)
    (hx : reduce Y e x = ∑ i, c i • fiber_y Y e i) :
    reduce Y e ⟨Y.pd j x, pd_mem_integral_subalgebra j x.2⟩ = ∑ i, P.pd j (c i) • fiber_y Y e i := by
  have h0 : x - ∑ i, c i • y_embedded_integral Y e i ∈ kernel_ideal Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simp [map_sum, map_smul, hx, fiber_y]
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp h0
  have ho' : (o : Y.E) * (y_image_of_t Y - e) = x - ∑ i, c i • Y.y (𝓑.ω i) := by
    simpa [gen_integral_element, y_embedded_integral] using congrArg Subtype.val ho
  have hd := congrArg (Y.pd j) ho'
  have hU : Y.pd j (y_image_of_t Y - e) = 0 := by simp [y_image_of_t, Y.pd_vanishes]
  rw [Derivation.leibniz, hU, smul_zero, zero_add, map_sub, map_sum, smul_eq_mul] at hd
  simp only [thm_pd_smul_basis] at hd
  have h1 : (⟨Y.pd j x, pd_mem_integral_subalgebra j x.2⟩ : integral_element_subalgebra Y e) - ∑ i, P.pd j (c i) • y_embedded_integral Y e i =
      ⟨Y.pd j o, pd_mem_integral_subalgebra j o.2⟩ * (gen_integral_element Y e - e) := by
    apply Subtype.ext
    simp [gen_integral_element, y_embedded_integral]
    linear_combination -hd
  have h2 : reduce Y e ((⟨Y.pd j x, pd_mem_integral_subalgebra j x.2⟩ : integral_element_subalgebra Y e) -
      ∑ i, P.pd j (c i) • y_embedded_integral Y e i) = 0 := by
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  rw [map_sub, sub_eq_zero, map_sum] at h2
  simpa [fiber_y] using h2

theorem thm_matrix_map_pd (e : ℕ) (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : integral_element_subalgebra Y e) :
    def_left_mul_matrix Y e ⟨Y.pd j f, pd_mem_integral_subalgebra j f.2⟩ = (def_left_mul_matrix Y e f).map (P.pd j) := by
  ext a b
  rw [Matrix.map_apply, thm_matrix_entry_formula, thm_matrix_entry_formula]
  set c := fun i => (def_basis_construction Y e).repr (reduce Y e (f * y_embedded_integral Y e b)) i with h_c_def_4
  have hc : reduce Y e (f * y_embedded_integral Y e b) = ∑ i, c i • fiber_y Y e i := by
    conv_lhs => rw [← (def_basis_construction Y e).sum_repr (reduce Y e (f * y_embedded_integral Y e b))]
    simp [c, thm_basis_eq_family]
  have hd := thm_reduce_pd_commute e j (f * y_embedded_integral Y e b) c hc
  have : (⟨Y.pd j ((f * y_embedded_integral Y e b : integral_element_subalgebra Y e) : Y.E), pd_mem_integral_subalgebra j (f * y_embedded_integral Y e b).2⟩ :
      integral_element_subalgebra Y e) = ⟨Y.pd j f, pd_mem_integral_subalgebra j f.2⟩ * y_embedded_integral Y e b :=
    Subtype.ext (by simp [Derivation.leibniz, y_embedded_integral, Y.pd_vanishes, mul_comm])
  rw [this] at hd
  rw [hd, thm_repr_linear_comb]

theorem thm_sub_x_ne_zero (e : ℕ) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : (e : P.L) - P.x p 𝓑.t ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← map_natCast (algebraMap k P.L), ← (P.x p).commutes] at h
  apply 𝓑.transcendental
  rw [← (P.x p).toRingHom.injective h]
  exact isAlgebraic_algebraMap _

theorem thm_aeval (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.uniformizer_x p = aeval (y_image_of_t Y) (X - C (P.x p 𝓑.t)) := by
  simp [ramification_data_heights_valuations_kahler.uniformizer_x, y_image_of_t]

theorem y_ne_zero (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.uniformizer_x p ≠ 0 := by
  intro h
  rw [thm_aeval] at h
  have := kernel_coefficients_vanish Y (Pi.single 0 (X - C (P.x p 𝓑.t)))
    (by simpa [Pi.single_apply, apply_ite (aeval (y_image_of_t Y)), ite_mul, omega_zero_maps_to_one] using h) 0
  exact X_sub_C_ne_zero _ (by simpa using this)

theorem thm_kernel_product_formula (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) :
    Y.uniformizer_x p * Y.kernel p = ∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l) := by
  rw [ramification_data_heights_valuations_kahler.kernel, mul_div_cancel₀ _ (y_ne_zero p)]

theorem thm_kernel_in_algebra (e : ℕ) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.kernel p ∈ integral_element_subalgebra Y e := by
  refine ⟨X - C (P.x p 𝓑.t), by simpa using thm_sub_x_ne_zero (P := P) e p, ?_⟩
  rw [← thm_aeval, thm_kernel_product_formula]
  refine is_span_of_omega.finsum_x _ fun l _ => ?_
  rw [Algebra.smul_def, ← aeval_C (y_image_of_t Y)]
  exact (is_span_of_omega_omega l).is_span_of_omega_smul _

variable (Y) in
def def_kernel_element (e : ℕ) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : integral_element_subalgebra Y e := ⟨Y.kernel p, thm_kernel_in_algebra e p⟩

theorem thm_reduce_kernel_formula (e : ℕ) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : reduce Y e (def_kernel_element Y e p) =
    reduce Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • y_embedded_integral Y e l) := by
  have h : aeval (gen_integral_element Y e) (X - C (P.x p 𝓑.t)) * def_kernel_element Y e p = ∑ l, P.x p (𝓑.dual l) • y_embedded_integral Y e l := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, aeval_coeq_modular_forms, def_kernel_element, y_embedded_integral]
    rw [← thm_aeval, thm_kernel_product_formula]
    simp
  have h' := congrArg (reduce Y e) h
  rw [map_mul, reduce_aeval_eq_eval, ← Algebra.smul_def] at h'
  rw [map_smul, ← h', smul_smul, eval_sub, eval_X, eval_C,
    inv_mul_cancel₀ (thm_sub_x_ne_zero e p), one_smul]

theorem thm_matrix_entry_aeval (e : ℕ) (l a b : Fin (𝓑.m + 1)) :
    def_left_mul_matrix Y e (y_embedded_integral Y e l) a b = aeval (e : P.L) (𝓑.table l b a) := by
  rw [thm_matrix_entry_formula, reduce_expansion e _ (fun c => (𝓑.table l b c).map (algebraMap k P.L))
    (by simp [y_embedded_integral, omega_mul_expansion]), thm_repr_linear_comb,
    eval_map_algebraMap]

theorem resolvent_matrix_decomposition (e : ℕ) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : def_left_mul_matrix Y e (def_kernel_element Y e p) =
    ((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • def_left_mul_matrix Y e (y_embedded_integral Y e l) := by
  have : def_left_mul_matrix Y e (def_kernel_element Y e p) =
      def_left_mul_matrix Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • y_embedded_integral Y e l) := by
    simp only [def_left_mul_matrix, AlgHom.comp_apply, thm_reduce_kernel_formula]
  rw [this, map_smul, map_sum]
  simp only [map_smul]

theorem aeval_in_span_singleton (e : ℕ) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (q : k[X]) : aeval (e : P.L) q ∈ P.sub_2 {p} := by
  rw [← map_natCast (algebraMap k P.L), aeval_algebraMap_apply]
  exact IntermediateField.algebraMap_mem _ _

theorem x_map_in_span_singleton (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : K) : P.x p f ∈ P.sub_2 {p} :=
  IntermediateField.subset_adjoin k _ (Set.mem_biUnion (Set.mem_singleton p) ⟨f, rfl⟩)

theorem resolvent_entry_in_span (e : ℕ) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (a b : Fin (𝓑.m + 1)) :
    def_left_mul_matrix Y e (def_kernel_element Y e p) a b ∈ P.sub_2 {p} := by
  rw [resolvent_matrix_decomposition, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_mem (inv_mem (sub_mem (IntermediateField.natCast_mem _ _) (x_map_in_span_singleton p _))) (sum_mem fun l _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, thm_matrix_entry_aeval]
  exact mul_mem (x_map_in_span_singleton p _) (aeval_in_span_singleton e p _)

theorem algebraMap_aeval_gen_commutes (q : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) = aeval 𝓑.t q := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem trace_omega_equals_diagonal_sum (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = aeval (AdjoinSimple.gen k 𝓑.t) (∑ a, 𝓑.table l a a) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, 𝓑.mul_eq]
  have : ∑ c, aeval 𝓑.t (𝓑.table l a c) * 𝓑.ω c =
      ∑ c, aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l a c) • 𝓑.ω c := by
    refine sum_congr rfl fun c _ => ?_
    rw [Algebra.smul_def, algebraMap_aeval_gen_commutes]
  rw [this, Basis.repr_sum_self]

theorem trace_omega_is_delta (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = if l = 0 then ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) else 0 := by
  split_ifs with h
  · subst h
    rw [𝓑.omega_zero_eq_one, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.trace_eq_aeval_minpoly l h

theorem sum_product_swap_option (l : Fin (𝓑.m + 1)) :
    ∑ a, 𝓑.table l a a = if l = 0 then ((𝓑.m + 1 : ℕ) : k[X]) else 0 := by
  apply adjoin_simple_gen_injective (𝓑 := 𝓑)
  rw [← trace_omega_equals_diagonal_sum, trace_omega_is_delta]
  split_ifs <;> simp

variable [CharZero k]

theorem dual_zero_times_m_plus_one_is_one : 𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsSeparable.of_integral _ _
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate k⟮𝓑.t⟯ K).1 _ fun n => ?_
  have h : Algebra.traceForm k⟮𝓑.t⟯ K (𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) - 1) = 0 := by
    refine 𝓑.ω.ext fun l => ?_
    have hc : ((𝓑.m + 1 : ℕ) : K) = algebraMap k⟮𝓑.t⟯ K ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) := by simp
    rw [Algebra.traceForm_apply, LinearMap.zero_apply, sub_mul, one_mul, map_sub, hc,
      mul_assoc, mul_comm, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul,
      𝓑.dual_basis_trace_identity, trace_omega_is_delta]
    split_ifs <;> simp
  exact LinearMap.congr_fun h n

theorem resolvent_trace_formula (e : ℕ) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) :
    (def_left_mul_matrix Y e (def_kernel_element Y e p)).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹ := by
  have h : ∀ l, (def_left_mul_matrix Y e (y_embedded_integral Y e l)).trace = if l = 0 then ((𝓑.m + 1 : ℕ) : P.L) else 0 := by
    intro l
    simp only [Matrix.trace, Matrix.diag_apply, thm_matrix_entry_aeval]
    rw [← map_sum, sum_product_swap_option]
    split_ifs <;> simp
  rw [resolvent_matrix_decomposition, Matrix.trace_smul, Matrix.trace_sum]
  have hd : P.x p (𝓑.dual 0) * ((𝓑.m + 1 : ℕ) : P.L) = 1 := by
    rw [← map_natCast (P.x p), ← map_mul, dual_zero_times_m_plus_one_is_one, map_one]
  simp only [Matrix.trace_smul, h, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hd, mul_one]

end adjoin_simple_basis_and_fiber

theorem main_result_heights_valuations_kahler_2 : adjoin_simple_basis_and_fiber := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  exact ⟨{
    O := adjoin_simple_basis_and_fiber.integral_element_subalgebra Y e
    mat := adjoin_simple_basis_and_fiber.def_left_mul_matrix Y e
    upper_range_set_is_closed := fun j _ hf => adjoin_simple_basis_and_fiber.pd_mem_integral_subalgebra j hf
    mat_map_eq := fun j f => adjoin_simple_basis_and_fiber.thm_matrix_map_pd e j f
    kernel_in_filtration := fun p => adjoin_simple_basis_and_fiber.thm_kernel_in_algebra e p
    mat_filtration := fun p a b => adjoin_simple_basis_and_fiber.resolvent_entry_in_span e p a b
    trace_eq_inv := fun p => adjoin_simple_basis_and_fiber.resolvent_trace_formula e p }⟩

end valuation_height_bounds_4.heights_valuations_kahler
