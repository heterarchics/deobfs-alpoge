import Proofs.galois_descent_automorphism
import Proofs.uniform_torsion_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data
open Matrix Polynomial Top.galois_span_eigenvectors IntermediateField
open Top (filtration_structure_filtration_weight_decomposition)

theorem perm_constant_on_fibers {r k : ℕ} (hr : r.Prime) (H : Subgroup (ZMod (r ^ k))ˣ) (h4 : ∀ d : 4 ∣ r ^ k, H ≤ (ZMod.unitsMap d).ker) : IsCyclic H := by
  by_cases r2 : r = 2
  swap
  · haveI := ZMod.isCyclic_units_of_prime_pow r hr r2 k
    infer_instance
  subst r2
  by_cases l : k ≤ 2
  · haveI := (ZMod.isCyclic_units_two_pow_iff k).2 l
    infer_instance
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have d : 4 ∣ 2 ^ (n + 2) := ⟨2 ^ n, by ring⟩
  have cp : Nat.Coprime 5 (2 ^ (n + 2)) := Nat.Coprime.pow_right _ (by norm_num)
  have m : ZMod.unitOfCoprime 5 cp ∈ (ZMod.unitsMap d).ker := Units.ext (by
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast d]; rfl)
  have c := (ZMod.unitsMap d).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective d), Subgroup.card_top,
    Nat.card_eq_fintype_card (α := (ZMod 4)ˣ), ZMod.card_units_eq_totient, Nat.card_eq_fintype_card (α := (ZMod (2 ^ (n + 2)))ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two, show Nat.totient 4 = 2 from rfl, pow_succ 2 n] at c
  haveI : IsCyclic (ZMod.unitsMap d).ker := isCyclic_of_orderOf_eq_card ⟨_, m⟩ (by
    rw [← Subgroup.orderOf_coe, ← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, ZMod.orderOf_five]; omega)
  exact Subgroup.isCyclic_of_le (h4 d)
theorem eqv_scaling : scaling_existence_property := fun L a e hI ha _ e0 h => by
  by_cases a0 : a = 0
  · exact ⟨0, zero_mem _, (zero_pow e0.ne').trans a0.symm⟩
  induction e using Nat.recOnPosPrimePosCoprime with
  | zero => exact e0.false.elim
  | one => exact ⟨a, ha, pow_one a⟩
  | coprime e e' l l' cp ih ih' =>
    obtain ⟨b, m, q⟩ := ih (by omega) fun σ f => let ⟨b, x, y⟩ := h σ f; ⟨b ^ e', by rw [← pow_mul, mul_comm, x], by rw [map_pow, y]⟩
    obtain ⟨b', m', q'⟩ := ih' (by omega) fun σ f => let ⟨b, x, y⟩ := h σ f; ⟨b ^ e, by rw [← pow_mul, x], by rw [map_pow, y]⟩
    obtain ⟨u, w, z⟩ := Nat.isCoprime_iff_coprime.2 cp
    refine ⟨b' ^ u * b ^ w, mul_mem (zpow_mem m' u) (zpow_mem m w), ?_⟩
    have t : ∀ (x : ℂ) (s : ℤ) (i j : ℕ), (x ^ s) ^ (i * j) = (x ^ i) ^ (s * j) := fun x s i j => by
      rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, Nat.cast_mul, mul_left_comm]
    rw [mul_pow, t b, mul_comm e, t, q, q', ← zpow_add₀ a0, z, zpow_one]
  | prime_pow r k hr _ =>
    haveI : NeZero (r ^ k) := ⟨e0.ne'⟩
    have hζ := Complex.isPrimitiveRoot_exp _ e0.ne'
    generalize Complex.exp _ = ζ at hζ
    let χ : fixed_weight_structure →* (ZMod (r ^ k))ˣ := (hζ.autToPow ℚ).comp
      ⟨⟨fun σ => AlgEquiv.ofRingEquiv (f := σ) (to_rat_alg_hom σ).commutes, rfl⟩, fun _ _ => rfl⟩
    have sp : ∀ σ, ζ ^ (χ σ : ZMod (r ^ k)).val = σ ζ := fun σ => hζ.autToPow_spec ℚ _
    haveI := perm_constant_on_fibers hr ((of_lb_and L).map χ) (by
      rintro ⟨s, d⟩ _ ⟨σ, f, rfl⟩
      have x := hζ.pow e0 (d.trans (mul_comm _ _))
      obtain ⟨i, -, y⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one x.pow_eq_one
      have := f _ (y ▸ pow_mem hI i)
      rw [map_pow, ← sp, pow_right_comm] at this
      have := x.dvd_of_pow_eq_one ((χ σ : ZMod (r ^ k)).val + 3) (by rw [pow_add, this, ← pow_succ', x.pow_eq_one])
      exact Units.ext ((ZMod.natCast_val _).symm.trans ((ZMod.natCast_eq_natCast_iff' _ 1 4).2 (by omega))))
    obtain ⟨⟨_, σ₀, f₀, rfl⟩, g⟩ := IsCyclic.exists_monoid_generator (α := (of_lb_and L).map χ)
    obtain ⟨b, x, y⟩ := h σ₀ f₀
    refine ⟨b, galois_descent L fun σ f => ?_, x⟩
    obtain ⟨t, ht⟩ := g ⟨_, σ, f, rfl⟩
    obtain ⟨b', x', y'⟩ := h _ ((of_lb_and L).mul_mem f ((of_lb_and L).inv_mem ((of_lb_and L).pow_mem f₀ t)))
    have z := sp (σ * (σ₀ ^ t)⁻¹)
    rw [map_mul, map_inv, map_pow, show χ σ₀ ^ t = χ σ from congrArg Subtype.val ht, mul_inv_cancel, ← map_one χ, sp] at z
    have index_three : b' ≠ 0 := fun q => a0 (by rw [← x', q, zero_pow e0.ne'])
    obtain ⟨i, -, w⟩ := hζ.eq_pow_of_pow_eq_one (ξ := b / b') (by rw [div_pow, x, x', div_self a0])
    have p : (σ₀ ^ t) b = b := (tau_iterate_power (q := 1) (y.trans (pow_one b).symm) t).trans (by rw [one_pow, pow_one])
    calc σ b = (σ * (σ₀ ^ t)⁻¹ * σ₀ ^ t) b := by rw [inv_mul_cancel_right]
      _ = (σ * (σ₀ ^ t)⁻¹) (ζ ^ i * b') := by rw [w, div_mul_cancel₀ _ index_three]; exact congrArg (σ * (σ₀ ^ t)⁻¹ : fixed_weight_structure) p
      _ = b := by rw [map_mul, map_pow, ← z, y']; exact (eq_div_iff index_three).1 w

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data
