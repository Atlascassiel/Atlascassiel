"""Check Sawin's extension counting formula on finite abelian examples.

Run with Python 3.10 or later. Each generator image is enumerated. The test
constructs the extensions using their relations and generates subgroups by
addition. It does not assume a formula for the number of surjections.
"""

from itertools import product
from math import prod


class Extension:
    """The ith lifted generator times base_orders[i] equals the kernel vector carries[i]."""

    def __init__(self, prime, base_orders, kernel_rank, carries):
        self.prime = prime
        self.base_orders = base_orders
        self.kernel_rank = kernel_rank
        self.carries = carries
        orders = base_orders + (prime,) * kernel_rank
        self.zero = (0,) * len(orders)
        self.elements = tuple(product(*(range(order) for order in orders)))

    def reduce(self, coordinates):
        rank = len(self.base_orders)
        kernel = list(coordinates[rank:])
        base = []
        for index, order in enumerate(self.base_orders):
            carry, remainder = divmod(coordinates[index], order)
            base.append(remainder)
            for j in range(self.kernel_rank):
                kernel[j] += carry * self.carries[index][j]
        return tuple(base) + tuple(value % self.prime for value in kernel)

    def add(self, left, right):
        return self.reduce(tuple(x + y for x, y in zip(left, right)))

    def multiply(self, scalar, element):
        return self.reduce(tuple(scalar * value for value in element))

    def generated_order(self, images):
        subgroup = {self.zero}
        for image in images:
            if image in subgroup:
                continue
            enlarged = set(subgroup)
            shift = image
            while shift not in subgroup:
                enlarged.update(self.add(x, shift) for x in subgroup)
                shift = self.add(shift, image)
            subgroup = enlarged
        return len(subgroup)

    def epimorphisms(self, source_orders):
        if prod(source_orders) % len(self.elements):
            return
        choices = [
            [x for x in self.elements if self.multiply(order, x) == self.zero]
            for order in source_orders
        ]
        for images in product(*choices):
            if self.generated_order(images) == len(self.elements):
                yield images


def check(prime, source_orders, target_orders, degree):
    target = Extension(prime, target_orders, 0, ((),) * len(target_orders))
    torsion = list(product(*(range(0, order, order // prime) for order in source_orders)))
    marked_sum = 0
    for images in target.epimorphisms(source_orders):
        killed = 0
        for element in torsion:
            image = target.zero
            for coefficient, generator_image in zip(element, images):
                image = target.add(image, target.multiply(coefficient, generator_image))
            killed += image == target.zero
        marked_sum += prod(killed - prime**j for j in range(degree))

    kernel = tuple(product(range(prime), repeat=degree))
    extension_sum = 0
    for carries in product(kernel, repeat=len(target_orders)):
        extension = Extension(prime, target_orders, degree, carries)
        extension_sum += sum(1 for _ in extension.epimorphisms(source_orders))
    weight = len(kernel) ** len(target_orders)
    assert extension_sum == weight * marked_sum, (prime, source_orders, target_orders, degree)
    print(prime, source_orders, target_orders, degree, marked_sum, extension_sum, weight)


if __name__ == "__main__":
    print("prime source_orders target_orders degree marked_sum extension_sum denominator")
    for example in [
        (3, (), (), 0),
        (3, (3, 3), (), 2),
        (3, (3,), (3,), 1),
        (3, (9,), (3,), 1),
        (3, (3, 3), (3,), 1),
        (3, (9, 3), (3, 3), 1),
        (3, (27,), (9,), 1),
        (3, (9, 3), (3,), 2),
        (3, (3, 3, 3), (3,), 2),
        (5, (25,), (5,), 1),
        (5, (5, 5), (5,), 1),
    ]:
        check(*example)
